import Test262SmGeneratorRuntimeKeys
import Test262SmGeneratorSyntaxGoal
import Test262AsyncSourceTextModel

/-!
CreateDynamicFunction receives independent parameter and body text. Invalid includes reserved Yield in a generator parameter and with in a strict body. Unknown syntax is outside the profile. The outer ordinary Function wrapper must itself compile successfully.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta (V key num str flag ascii unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish textToken numberToken)
open SmGeneratorSyntax (directive rescan Recovered recovered)

inductive Parameter where
  | none | name | reserved
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | empty | yieldNumber (n : Nat) | returnNumber (n : Nat)
  | yieldLocal | returnLocal | returnYield | scoped (strict : Bool)
  deriving Repr, Lean.ToExpr

def formals : Tokens → Option Parameter
  | [] => some .none
  | [⟨.word "a",_⟩] => some .name
  | [⟨.word "yield",_⟩] => some .reserved
  | _ => none

def body (ts : Tokens) : Option Body := do
  if ts.isEmpty then return .empty
  if let ⟨.word "yield",_⟩::⟨.number n,false⟩::t := ts then
    let [] ← finish t | none
    return .yieldNumber n
  if let ⟨.word "return",_⟩::⟨.number n,false⟩::t := ts then
    let [] ← finish t | none
    return .returnNumber n
  if let ⟨.word "yield",_⟩::⟨.word "a",false⟩::t := ts then
    let [] ← finish t | none
    return .yieldLocal
  if let ⟨.word "return",_⟩::⟨.word "a",false⟩::t := ts then
    let [] ← finish t | none
    return .returnLocal
  if let ⟨.word "return",_⟩::⟨.word "yield",false⟩::t := ts then
    let [] ← finish t | none
    return .returnYield
  let (strict,t) := match take [directive,.semi] ts with
    | none => (false,ts)
    | some t => (true,t)
  let t ← take [.word "with",.lp,.word "x",.rp,.word "return"] t
  let [] ← finish (← take [.word "foo"] (← tight t)) | none
  pure (.scoped strict)

structure Parsed where
  parameter : Parameter
  statement : Body
  deriving Repr, Lean.ToExpr

def block (s : Text) := [10] ++ s ++ [10]

def parseArguments (args : List Text) : Option Parsed := do
  let (p,b) := GeneratorMeta.Dynamic.partition args
  let param ← formals (← rescan p)
  let stmt ← body (← rescan (block b))
  pure ⟨param,stmt⟩

def Reparsed (args : List Text) (r : Parsed) :=
  let (p,b) := GeneratorMeta.Dynamic.partition args
  ∃ ps bs, Recovered p ps ∧ Recovered (block b) bs ∧
    formals ps = some r.parameter ∧ body bs = some r.statement

theorem separate {args r} (read : parseArguments args = some r) : Reparsed args r := by
  unfold parseArguments at read
  obtain ⟨_,hp,rest⟩ := unpack read
  obtain ⟨_,readP,rest⟩ := unpack rest
  obtain ⟨_,hb,rest⟩ := unpack rest
  obtain ⟨_,readB,formed⟩ := unpack rest
  cases formed
  exact ⟨_,_,recovered hp,recovered hb,readP,readB⟩

def Parsed.invalid : Parsed → Bool
  | ⟨.reserved,_⟩ | ⟨_,.scoped true⟩ => true
  | _ => false

theorem invalid_iff (p : Parsed) :
    p.invalid = true ↔ p.parameter = .reserved ∨ p.statement = .scoped true := by
  obtain ⟨x,s⟩ := p
  cases x <;> cases s <;> simp [Parsed.invalid]
  all_goals rename_i b;cases b <;> simp

-- No generated function is executed. Only its metadata, prototype and
-- source survive. The separately parsed body is kept in Reparsed.
def Parsed.shape (p : Parsed) : GeneratorMeta.Code :=
  {parameters := if p.parameter = .name then ["a"] else []}

def spelling (args : List Text) :=
  let (p,b) := GeneratorMeta.Dynamic.partition args
  AsyncSourceText.Flavor.generator.intro ++ ascii " anonymous(" ++ p ++ [10] ++
    ascii ") {" ++ block b ++ [125]

def displayed (available : Bool) (s : Text) :=
  if available then AsyncSourceText.stringify (.literal s) else none

theorem exact_display (s t : Text) : displayed true s = some t ↔ s = t :=
  ⟨fun e => Option.some.inj e,fun e => congrArg some e⟩

theorem hidden_display (s : Text) : displayed false s = none := rfl

def Created (p : Parsed) :=
  let (i,w) := declared.generator "anonymous" p.shape
  ∃ proto, declared.heap.node proto = none ∧ declared.heap.node i = none ∧ proto ≠ i ∧
    w.heap.node proto = some GeneratorMeta.prototypeObject ∧
    w.heap.node i = some (GeneratorMeta.generatorObject proto "anonymous" p.shape) ∧
    w.role i = GeneratorMeta.Role.generator p.shape ∧ Instance w i 4 5 true ∧
    Data w i (key "toString") (.object 11)

theorem created (p : Parsed) : Created p := by
  obtain ⟨_,ne,a,b,c,d,_,e⟩ := GeneratorMeta.generated declared "anonymous" p.shape
  refine ⟨_,a,b,ne,c,d,e,?_,?_⟩
  · exact instance_of _ _ _ _ _ rfl rfl rfl rfl
  · exact GeneratorMeta.data_get (h:=(declared.generator "anonymous" p.shape).2) rfl _

def arguments (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← take [.lp] ts
  if let some t := take [.rp] t then return ([],t)
  let (a,t) ← textToken t
  if let some t := take [.rp] t then return ([a],t)
  let (b,t) ← textToken (← take [.comma] t)
  pure ([a,b],← take [.rp] t)

def wrapper (s : Text) : Option (List Text) := do
  let ts ← rescan (block s)
  let (args,t) ← arguments (← take [.word "GeneratorFunction"] ts)
  let [] ← finish t | none
  pure args

def CompiledWrapper (s : Text) (args : List Text) :=
  ∃ ts tail rest, Recovered (block s) ts ∧ take [.word "GeneratorFunction"] ts = some tail ∧
    arguments tail = some (args,rest) ∧ finish rest = some []

theorem wrapped (ok : wrapper s = some args) : CompiledWrapper s args := by
  unfold wrapper at ok
  obtain ⟨_,a,rest⟩ := unpack ok
  obtain ⟨_,b,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,c,rest⟩ := unpack rest
  obtain ⟨t,d,rest⟩ := unpack rest
  cases t <;> cases rest
  exact ⟨_,_,_,recovered a,b,c,d⟩

end JsProof.Test262.SmGeneratorRuntime
