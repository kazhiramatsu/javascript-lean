import JFlowEnvironment

/-!
Decode source expressions into the shared arithmetic tree. A successful
decode carries its own equality to the input AST. Every unsupported form,
including updates and other effects, returns none.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.ReadFormula
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment

abbrev Term := ArithmeticTree.Formula String Empty
abbrev Decoded (e : Flow.Expr) := {t : Term // source id t = e}

def unary (op : Unary) {a : Flow.Expr} (arg : Decoded a) :
    Option (Decoded (.unary op a)) :=
  match op with
  | .pos => some ⟨.prefixOp .plus arg.val,congrArg (Flow.Expr.unary .pos) arg.property⟩
  | .neg => some ⟨.prefixOp .minus arg.val,congrArg (Flow.Expr.unary .neg) arg.property⟩
  | .complement =>
    some ⟨.prefixOp .bits arg.val,congrArg (Flow.Expr.unary .complement) arg.property⟩
  | _ => none

def combine {op : Binary} {code : Objects.Compound.Binary}
    (pair : SourceConversion.Operator op code) {a b : Flow.Expr}
    (l : Decoded a) (r : Decoded b) : Decoded (.binary op a b) :=
  ⟨.arithmetic pair l.val r.val,congr (congrArg (Flow.Expr.binary op) l.property) r.property⟩

def binary (op : Binary) {a b : Flow.Expr} (l : Decoded a) (r : Decoded b) :
    Option (Decoded (.binary op a b)) :=
  match op with
  | .add => some (combine .add l r)
  | .sub => some (combine .sub l r)
  | .mul => some (combine .mul l r)
  | .div => some (combine .div l r)
  | .rem => some (combine .rem l r)
  | .exp => some (combine .exp l r)
  | .shl => some (combine .shl l r)
  | .shr => some (combine .shr l r)
  | .ushr => some (combine .ushr l r)
  | .band => some (combine .band l r)
  | .bxor => some (combine .bxor l r)
  | .bor => some (combine .bor l r)
  | .andOp =>
    some ⟨.choice true l.val r.val,congr (congrArg (Flow.Expr.binary .andOp) l.property) r.property⟩
  | .orOp =>
    some ⟨.choice false l.val r.val,congr (congrArg (Flow.Expr.binary .orOp) l.property) r.property⟩
  | _ => none

def decode : Nat → (e : Flow.Expr) → Option (Decoded e)
  | 0, _ => none
  | _+1, .ident key => some ⟨.arg key,rfl⟩
  | _+1, .lit (.primitive (.number n)) => some ⟨.constant _ (.real n),rfl⟩
  | _+1, .lit (.primitive (.big z)) => some ⟨.constant _ (.int z),rfl⟩
  | n+1, .unary op a => do unary op (← decode n a)
  | n+1, .binary op a b => do binary op (← decode n a) (← decode n b)
  | _, _ => none

variable {sys : Machine} {m : Module} {s : World} {h : BinaryScript.World}
  {e : Flow.Expr} {t : Term}

def translate (budget : Nat) (expr : Flow.Expr) : Option Term :=
  (decode budget expr).map Subtype.val

theorem accepted {n : Nat} (ok : translate n e = some t) : source id t = e := by
  obtain ⟨d,_,rfl⟩ := Objects.Assign.map_some ok
  exact d.property

theorem execute (d : Decoded e) (inputs : Inputs m s h id d.val) (r : Reply) (last : World) :
    Runs sys (eval m e) s r last ↔
      last = s ∧ ∃ c, VM.Trace BinaryComposition.expansion
        (VM.start (BinaryComposition.expr true (replay id d.val)) h)
        (VM.start (.done c) h) ∧ reply c = r := by
  obtain ⟨term,rfl⟩ := d
  exact execution term inputs r last

def body (m : Module) (stmts : List Stmt) : Action Val := Act.finishCall (execList m stmts)

theorem return_value {f : Computation} (sub : Stable sys s h (eval m e) f) :
    Stable sys s h (body m [.ret e]) f := by
  cases sub with
  | value sc ran hit => exact .value sc (Runs.returned ran) hit
  | abrupt ran hit =>
    rename_i err
    refine .abrupt (err := err) (Runs.returnedError ?_ ran) hit
    cases err with
    | typeError => exact .inl rfl
    | rangeError => exact .inr (.inl rfl)
    | referenceError => exact .inr (.inr (.inl rfl))
    | thrown v => exact .inr (.inr (.inr ⟨v,rfl⟩))
  | missing blocked noResult =>
    refine .missing (fun _ _ ran => ?_) noResult
    obtain ⟨_,_,ranList,_⟩ := Runs.bind_iff.mp ran
    rw [execList] at ranList
    obtain ⟨_,_,ranStmt,_⟩ := Runs.bind_iff.mp ranList
    rw [exec] at ranStmt
    obtain ⟨_,_,ranExpr,_⟩ := Runs.bind_iff.mp ranStmt
    exact blocked _ _ ranExpr

def function (n : Nat) (fn : Flow.Decl) : Option Term :=
  match fn.body with
  | [.ret expr] => translate n expr
  | _ => none

variable {n : Nat} {fn : Flow.Decl}

theorem shape (ok : function n fn = some t) : fn.body = [.ret (source id t)] := by
  unfold function at ok
  split at ok
  · rw [accepted ok]
    assumption
  · cases ok

theorem stable (ok : function n fn = some t) (inputs : Inputs m s h id t) :
    Stable sys s h (body m fn.body) (BinaryScript.evaluate true (replay id t)) := by
  rw [shape ok]
  exact return_value (program t inputs)

end JsProof.JSCert.FlowBridge.ReadFormula
