import JFlowActionScan

/-!
Keep the direct arithmetic profile where it applies. For a value that
writes to visible bindings, use the interpreter carrying a local journal.
Both routes yield the same kind of checked statement or block.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.LinkCalls
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers CallArguments
variable {m : Module} {keys : List String} {name : String}
  {a b : Flow.Expr} {es : List Flow.Expr}

def value (depth : Nat) (table : Table m) (context : Flow.Decl)
    (rights : Bindings.Rights) (e : Flow.Expr) :
    Option (Calculation m context.params e ⊕ Effects.Numeric m context.params rights e) :=
  match expression table context depth e with
  | some code => some (.inl code)
  | none => (Effects.compile table context rights depth).1 e |>.map Sum.inr

def condition (depth : Nat) (table : Table m) (context : Flow.Decl)
    (rights : Bindings.Rights) (e : Flow.Expr) :
    Option (Condition.Test m context.params e ⊕ Effects.Predicate m context.params rights e) :=
  match (readers table context depth).2 e with
  | some code => some (.inl code)
  | none => (Effects.compile table context rights depth).2 e |>.map Sum.inr

def statement (depth : Nat) (table : Table m) (context : Flow.Decl)
    (rights : Bindings.Rights) (e : Flow.Expr) :
    Option (Pieces.Piece m context.params rights (.expr e)) :=
  match effect depth table context rights e with
  | some code => some code
  | none => (Effects.compile table context rights depth).2 e |>.map Effects.discarded

def returning (depth : Nat) (table : Table m) (context : Flow.Decl)
    (rights : Bindings.Rights) (e : Flow.Expr) (rest : List Stmt) :
    Option (Blocks.Program m context.params (.ret e :: rest) rights) := do
  let arg ← value depth table context rights e
  return arg.elim (fun c => Blocks.returned c rest) (fun c => Effects.finish c rest)

mutual
  /-- Inside a lexical scope the end of a statement list is a normal
  completion. Only surrounding code can use that completion. -/
  def inner (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (ss : List Stmt) → Option (Pieces.Body m context.params rights ss)
    | 0, _ => none
    | _+1, [] => some Pieces.empty
    | n+1, .declare w name rhs :: rest => do
      let arg ← value depth table context rights rhs
      let next := {context with params := name :: context.params}
      let tail ← inner depth table next (Bindings.shadow rights name w) n rest
      return arg.elim (fun c => Lexical.declare w name c tail) (fun c => Effects.inner w name c tail)
    | n+1, first :: rest => do
      let head ← piece depth table context rights n first
      let tail ← inner depth table context rights n rest
      return Pieces.cons head tail

  def piece (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (stmt : Stmt) → Option (Pieces.Piece m context.params rights stmt)
    | 0, _ => none
    | _+1, .expr e => statement depth table context rights e
    | _+1, .skip => some NestedControl.skip
    | _+1, .ret e => do
      return (← value depth table context rights e).elim NestedControl.returned Effects.returned
    | n+1, .block ss => do return Lexical.block (← inner depth table context rights n ss)
    | n+1, .branch e a b => do
      let test ← condition depth table context rights e
      let yes ← piece depth table context rights n a
      let no ← piece depth table context rights n b
      return test.elim (fun c => NestedControl.branch c yes no) (fun c => Effects.choice c yes no)
    | _, _ => none
end

mutual
  /-- The suffix is compiled once and shared by both arms. A returning
  arm does not need a continuation. A fallthrough arm must supply one. -/
  def sequence (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (ss : List Flow.Stmt) → Option (Blocks.Program m context.params ss rights)
    | 0, _ => none
    | _+1, [.ret e] => returning depth table context rights e []
    | n+1, .declare w name rhs :: rest => do
      let init ← value depth table context rights rhs
      let next := {context with params := name :: context.params}
      let more ← sequence depth table next (Bindings.shadow rights name w) n rest
      return init.elim (fun c => Blocks.declare w name c more) (fun c => Effects.declare w name c more)
    | n+1, .expr e :: rest => do
      return Pieces.before (← statement depth table context rights e)
        (← sequence depth table context rights n rest)
    | n+1, .skip :: rest => do return Control.skip (← sequence depth table context rights n rest)
    | n+1, [.block ss] => do return Control.block (← sequence depth table context rights n ss) []
    | n+1, .block ss :: rest => do
      let head ← inner depth table context rights n ss
      return Pieces.before (Lexical.block head) (← sequence depth table context rights n rest)
    | n+1, .branch e a b :: rest => do
      let test ← condition depth table context rights e
      let next := sequence depth table context rights n rest
      let yes ← arm depth table context rights n rest next a
      let no ← arm depth table context rights n rest next b
      return test.elim (fun c => Control.branch c yes no) (fun c => Effects.branch c yes no)
    | _, _ => none

  def arm (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (rest : List Flow.Stmt) → Option (Blocks.Program m context.params rest rights) →
        (stmt : Flow.Stmt) → Option (Blocks.Program m context.params (stmt :: rest) rights)
    | 0, _, _, _ => none
    | _+1, _, next, .expr e => do
      return Pieces.before (← statement depth table context rights e) (← next)
    | _+1, _, next, .skip => do return Control.skip (← next)
    | _+1, rest, _, .ret e => returning depth table context rights e rest
    | n+1, rest, none, .block ss => do
      return Control.block (← sequence depth table context rights n ss) rest
    | n+1, rest, some next, .block ss =>
      match sequence depth table context rights n ss with
      | some terminated => some (Control.block terminated rest)
      | none => do return Pieces.before (Lexical.block (← inner depth table context rights n ss)) next
    | n+1, rest, next, .branch e a b => do
      let test ← condition depth table context rights e
      let yes ← arm depth table context rights n rest next a
      let no ← arm depth table context rights n rest next b
      return test.elim (fun c => Control.branch c yes no) (fun c => Effects.branch c yes no)
    | _, _, _, _ => none
end

def statements (depth : Nat) (table : Table m) (context : Flow.Decl) :=
  sequence depth table context Bindings.writable depth

def procedure (depth : Nat) (table : Table m) (fn : Flow.Decl) : Option (Procedure m fn) :=
  if distinct : fn.params.Nodup then do
    return ⟨distinct,← statements depth table fn fn.body⟩
  else none

theorem parameter_distinct {depth : Nat} {table : Table m} {fn : Flow.Decl}
    {p : Procedure m fn} (built : procedure depth table fn = some p) : fn.params.Nodup := by
  rw [procedure] at built
  split at built
  · assumption
  · cases built

end JsProof.JSCert.FlowBridge.LinkCalls
