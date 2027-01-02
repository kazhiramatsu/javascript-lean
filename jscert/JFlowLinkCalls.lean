import JFlowExpressionStmt

/-!
Compile expressions using only already proved destinations. A lookup
must name an unshadowed declaration in this exact module. A nested call
is never rewritten to substitution before evaluating its arguments.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.LinkCalls
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers CallArguments
variable {m : Module} {keys : List String} {name : String}
  {a b : Flow.Expr} {es : List Flow.Expr}

structure Target (m : Module) where
  address : Nat
  fn : Flow.Decl
  found : Module.functionAt m address = some fn
  proof : Procedure m fn

abbrev Table (m : Module) := List (Target m)

def lookup (i : Nat) : Table m → Option {p : Target m // p.address = i}
  | [] => none
  | head :: tail =>
    if same : head.address = i then some ⟨head,same⟩ else lookup i tail

theorem not_shadowed (free : ¬keys.any (fun a => a == name) = true) : name ∉ keys := by
  induction keys with
  | nil => intro h; cases h
  | cons key rest ih =>
    intro used
    change ¬((key == name) || rest.any (fun a => a == name)) = true at free
    rcases List.mem_cons.mp used with rfl | later
    · apply free
      have cmp : (name == name) = true := @decide_eq_true _ (String.decEq name name) rfl
      rw [cmp]
      rfl
    · exact ih (fun yes => free (by rw [yes]; cases key == name <;> rfl)) later

def named (table : Table m) (name : String) (args : Vector m keys es) :
    Option (Calculation m keys (.call (.ident name) es)) :=
  if shadow : keys.any (fun a => a == name) then none
  else
    match found : Module.resolve m name with
    | none => none
    | some i => do
      let z ← lookup i table
      if enough : z.val.fn.params.length ≤ es.length then
        some (CallArguments.call (not_shadowed shadow) (found.trans (congrArg some z.property.symm))
          z.val.found z.val.proof args enough)
      else none

def unary (op : Unary) (arg : Calculation m keys a) :
    Option (Calculation m keys (.unary op a)) :=
  match op with
  | .pos => some (CallLift.unary .plus arg)
  | .neg => some (CallLift.unary .minus arg)
  | .complement => some (CallLift.unary .bits arg)
  | _ => none

def binary (op : Binary) (left : Calculation m keys a) (right : Calculation m keys b) :
    Option (Calculation m keys (.binary op a b)) :=
  match op with
  | .add => CallLift.arithmetic .add left right
  | .sub => CallLift.arithmetic .sub left right
  | .mul => CallLift.arithmetic .mul left right
  | .div => CallLift.arithmetic .div left right
  | .rem => CallLift.arithmetic .rem left right
  | .exp => CallLift.arithmetic .exp left right
  | .shl => CallLift.arithmetic .shl left right
  | .shr => CallLift.arithmetic .shr left right
  | .ushr => CallLift.arithmetic .ushr left right
  | .band => CallLift.arithmetic .band left right
  | .bor => CallLift.arithmetic .bor left right
  | .bxor => CallLift.arithmetic .bxor left right
  | .andOp => some (CallLift.choice true left right)
  | .orOp => some (CallLift.choice false left right)
  | _ => none

abbrev Reader (m : Module) (context : Flow.Decl) :=
  (e : Flow.Expr) → Option (Calculation m context.params e)

abbrev Guard (m : Module) (context : Flow.Decl) :=
  (e : Flow.Expr) → Option (Condition.Test m context.params e)

def nested (table : Table m) (context : Flow.Decl) (read : Reader m context)
    (test : Guard m context) : Reader m context
  | .unary op e => do unary op (← read e)
  | .binary op l r => do binary op (← read l) (← read r)
  | .call (.ident key) args => do named table key (← gather read args)
  | .choose c a b => do return Branches.conditional (← test c) (← read a) (← read b)
  | .comma a b => do return Branches.comma (← test a) (← read b)
  | _ => none

def predicate (context : Flow.Decl) (read : Reader m context) (test : Guard m context)
    (numeric : Reader m context) : Guard m context
  | .lit (.primitive (.flag b)) => some (Condition.literal b)
  | .unary .not a => do return Branches.negate (← test a)
  | .binary .andOp a b => do return Branches.logical true (← test a) (← test b)
  | .binary .orOp a b => do return Branches.logical false (← test a) (← test b)
  | .binary .eq a b => do return Condition.comparison .eq (← read a) (← read b)
  | .binary .ne a b => do return Condition.comparison .ne (← read a) (← read b)
  | .binary .lt a b => do return Condition.comparison .lt (← read a) (← read b)
  | .binary .le a b => do return Condition.comparison .le (← read a) (← read b)
  | .binary .gt a b => do return Condition.comparison .gt (← read a) (← read b)
  | .binary .ge a b => do return Condition.comparison .ge (← read a) (← read b)
  | .binary (.loose inv) a b => do return Condition.comparison (.loose inv) (← read a) (← read b)
  | e => do return Condition.integer (← numeric e)

/-- Maximal call-free arithmetic subtrees still have a direct Test262 trace. -/
def readers (table : Table m) (context : Flow.Decl) : Nat → Reader m context × Guard m context
  | 0 => (fun _ => none,fun _ => none)
  | n+1 =>
    let prev := readers table context n
    let read : Reader m context := fun e =>
      match hit : translate (n+1) e with
      | none => nested table context prev.1 prev.2 e
      | some t =>
        if inside : Arguments.inScope context t then
          if safe : Integers.allowed t then
            some (Frames.leaf (accepted hit) (fun _ i => Arguments.local_name inside i) safe)
          else none
        else none
    (read,predicate context prev.1 prev.2 read)

def expression (table : Table m) (context : Flow.Decl) (depth : Nat) : Reader m context :=
  (readers table context depth).1

def strict : Binary → Bool
  | .andOp | .orOp | .coalesce => false
  | _ => true

theorem strict_eager {op : Binary} (hit : strict op = true) (v : Val) :
    shortCircuit op v = none := by
  cases op <;> first | rfl | cases hit

def logical (rights : Bindings.Rights) (bound : name ∈ keys)
    {rhs : Flow.Expr} (x : Calculation m keys rhs) :
    (op : Binary) → Option (Pieces.Piece m keys rights (.expr (.modify op (.ident name) rhs)))
  | .andOp => some (LogicalWrites.choose (op := .andOp) (value := fun v => Flow.truth (big v)) bound (fun _ => rfl) x)
  | .orOp => some (LogicalWrites.choose (op := .orOp) (value := fun v => !Flow.truth (big v)) bound (fun _ => rfl) x)
  | .coalesce => some (LogicalWrites.choose (op := .coalesce) (value := fun _ => false) bound (fun _ => rfl) x)
  | _ => none

def modify (depth : Nat) (table : Table m) (context : Flow.Decl)
    (rights : Bindings.Rights)
    (bound : name ∈ context.params) (rhs : Flow.Expr) (op : Binary) :
    Option (Pieces.Piece m context.params rights (.expr (.modify op (.ident name) rhs))) :=
  if eager : strict op then do
    let expr ← expression table context depth (.binary op (.ident name) rhs)
    return Modify.eager bound (strict_eager eager) expr
  else do
    let x ← expression table context depth rhs
    logical rights bound x op

def effect (depth : Nat) (table : Table m) (context : Flow.Decl)
    (rights : Bindings.Rights) :
    (e : Flow.Expr) → Option (Pieces.Piece m context.params rights (.expr e))
  | .assign (.ident key) rhs => do
    if bound : context.params.any (fun x => x == key) then
      return Writes.assign (Arguments.present bound) (← expression table context depth rhs)
    else none
  | .modify op (.ident key) rhs => do
    if bound : context.params.any (fun x => x == key) then
      modify depth table context rights (Arguments.present bound) rhs op
    else none
  | .update inc post (.ident key) => do
    if bound : context.params.any (fun x => x == key) then
      let binary ← expression table context depth (.binary (Updates.op inc) (.ident key) (.lit (big 1)))
      return Updates.step (post := post) (Arguments.present bound) binary
    else none
  | e => do return ExpressionStmt.discard (← (readers table context depth).2 e)

mutual
  /-- Inside a lexical scope the end of a statement list is a normal
  completion. Only surrounding code can use that completion. -/
  def inner (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (ss : List Stmt) → Option (Pieces.Body m context.params rights ss)
    | 0, _ => none
    | _+1, [] => some Pieces.empty
    | n+1, .declare w name rhs :: rest => do
      let value ← expression table context depth rhs
      let next := {context with params := name :: context.params}
      let tail ← inner depth table next (Bindings.shadow rights name w) n rest
      return Lexical.declare w name value tail
    | n+1, first :: rest => do
      let head ← piece depth table context rights n first
      let tail ← inner depth table context rights n rest
      return Pieces.cons head tail

  def piece (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (stmt : Stmt) → Option (Pieces.Piece m context.params rights stmt)
    | 0, _ => none
    | _+1, .expr e => effect depth table context rights e
    | _+1, .skip => some NestedControl.skip
    | _+1, .ret e => do return NestedControl.returned (← expression table context depth e)
    | n+1, .block ss => do return Lexical.block (← inner depth table context rights n ss)
    | n+1, .branch e a b => do
      let test ← (readers table context depth).2 e
      let yes ← piece depth table context rights n a
      let no ← piece depth table context rights n b
      return NestedControl.branch test yes no
    | _, _ => none
end

mutual
  /-- The suffix is compiled once and shared by both arms. A returning
  arm does not need a continuation. A fallthrough arm must supply one. -/
  def sequence (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (ss : List Flow.Stmt) → Option (Blocks.Program m context.params ss rights)
    | 0, _ => none
    | _+1, [.ret e] => do return Blocks.returned (← expression table context depth e)
    | n+1, .declare w name rhs :: rest => do
      let init ← expression table context depth rhs
      let next := {context with params := name :: context.params}
      let more ← sequence depth table next (Bindings.shadow rights name w) n rest
      return Blocks.declare w name init more
    | n+1, .expr e :: rest => do
      return Pieces.before (← effect depth table context rights e)
        (← sequence depth table context rights n rest)
    | n+1, .skip :: rest => do return Control.skip (← sequence depth table context rights n rest)
    | n+1, [.block ss] => do return Control.block (← sequence depth table context rights n ss) []
    | n+1, .block ss :: rest => do
      let head ← inner depth table context rights n ss
      return Pieces.before (Lexical.block head) (← sequence depth table context rights n rest)
    | n+1, .branch e a b :: rest => do
      let test ← (readers table context depth).2 e
      let next := sequence depth table context rights n rest
      let yes ← arm depth table context rights n rest next a
      let no ← arm depth table context rights n rest next b
      return Control.branch test yes no
    | _, _ => none

  def arm (depth : Nat) (table : Table m) (context : Flow.Decl) (rights : Bindings.Rights) :
      Nat → (rest : List Flow.Stmt) → Option (Blocks.Program m context.params rest rights) →
        (stmt : Flow.Stmt) → Option (Blocks.Program m context.params (stmt :: rest) rights)
    | 0, _, _, _ => none
    | _+1, _, next, .expr e => do
      return Pieces.before (← effect depth table context rights e) (← next)
    | _+1, _, next, .skip => do return Control.skip (← next)
    | _+1, rest, _, .ret e => do return Blocks.returned (← expression table context depth e) rest
    | n+1, rest, none, .block ss => do
      return Control.block (← sequence depth table context rights n ss) rest
    | n+1, rest, some next, .block ss =>
      match sequence depth table context rights n ss with
      | some terminated => some (Control.block terminated rest)
      | none => do return Pieces.before (Lexical.block (← inner depth table context rights n ss)) next
    | n+1, rest, next, .branch e a b => do
      let test ← (readers table context depth).2 e
      let yes ← arm depth table context rights n rest next a
      let no ← arm depth table context rights n rest next b
      return Control.branch test yes no
    | _, _, _, _ => none
end

def statements (depth : Nat) (table : Table m) (context : Flow.Decl) :=
  sequence depth table context Bindings.writable depth

def procedure (depth : Nat) (table : Table m) (fn : Flow.Decl) : Option (Procedure m fn) :=
  if distinct : fn.params.Nodup then do
    return ⟨distinct,← statements depth table fn fn.body⟩
  else none

end JsProof.JSCert.FlowBridge.LinkCalls
