import Test262AsyncMetaLex

/-!
A literal async generator expression may be called to create a
suspended instance. Its body cannot be resumed here. Dynamic constructors
accept independently checked parameter and body source. Only inert empty
bodies and unexecuted unqualified x or y references are admitted. All
calls which can reach HostEnsureCanCompileStrings are classified separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open GeneratorMeta (Term Body Code key)
open Values (Datum)

def safeName (x : String) := x == "x" || x == "y"

def admitted (args : List Datum) : Bool :=
  match GeneratorMeta.Dynamic.compile args with
  | none => false
  | some code =>
    code.parameters.all safeName &&
    match code.body with
    | .empty => true
    | .discard x => safeName x
    | _ => false

def strings : Nat → Reader (List Datum)
  | _,⟨.rp,_⟩ :: ts => some ([],ts)
  | fuel+1,⟨.str v,_⟩ :: ts => do
    match take [.comma] ts with
    | some more =>
      let (args,ts) ← strings fuel more
      pure (.text v :: args,ts)
    | none => pure ([.text v],← take [.rp] ts)
  | _,_ => none

def ctor := "AsyncGeneratorFunction"

def dynamicTerm (construct : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  let (args,ts) ← strings 12 (← take [.word ctor,.lp] ts)
  guard (admitted args)
  let expr := if construct then Term.construct ctor args else Term.call (.binding ctor) args
  pure (expr,ts)

def generatorLiteral (ts : Tokens) : Option Tokens := do
  take [.lp,.rp,.lc,.rc] (← asyncPrefix ts)

def constructorBinding (ts : Tokens) : Option (Term × Tokens) := do
  let ts ← take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts
  let ts ← take [.rp,.dot,.word "constructor"] (← generatorLiteral ts)
  pure (.field (.inspect .prototype (.generator none .empty)) (key "constructor"),ts)

def atom (nested : Reader Term) (ts : Tokens) : Option (Term × Tokens) := do
  if let some (d,rest) := literal ts then return (.datum d,rest)
  if let some rest := generatorLiteral ts then
    let gen := Term.generator none .empty
    if let some more := take [.lp,.rp] rest then return (.call gen [],more)
    return (gen,rest)
  if let some tail := take [.word "new"] ts then return ← dynamicTerm true tail
  if (take [.word ctor,.lp] ts).isSome then return ← dynamicTerm false ts
  if let some rest := take [.word "Object",.dot] ts then
    let (name,rest) ← word rest
    let op ← match name with
      | "getPrototypeOf" => some GeneratorMeta.Test.prototype
      | "isExtensible" => some GeneratorMeta.Test.extensible
      | _ => none
    let (e,rest) ← nested (← take [.lp] rest)
    return (.inspect op e,← take [.rp] rest)
  let (x,ts) ← binding ts
  pure (.binding x,ts)

def suffix : Nat → Term → Reader Term
  | 0,_,_ => none
  | fuel+1,e,ts => do
    if let some tail := take [.dot,.word "hasOwnProperty",.lp] ts then
      let (k,tail) ← property tail
      guard (k == key "length" || k == key "name")
      return (.has true e k,← take [.rp] tail)
    if let some tail := take [.dot] ts then
      let (name,tail) ← word tail
      guard (["constructor","prototype","name","length","next","return","throw"].contains name)
      return ← suffix fuel (.field e (key name)) tail
    if let some tail := take [.lb,.word "Symbol",.dot,.word "asyncIterator",.rb] ts then
      return ← suffix fuel (.field e selfKey) tail
    pure (e,ts)

def expression : Nat → Reader Term
  | 0,_ => none
  | fuel+1,ts => do
    let (op,ts) := match ts with
      | ⟨.word "typeof",_⟩ :: tail => (some GeneratorMeta.Test.kind,tail)
      | ⟨.bang,_⟩ :: tail => (some GeneratorMeta.Test.negate,tail)
      | _ => (none,ts)
    let (base,ts) ← atom (expression fuel) ts
    let (value,ts) ← suffix 10 base ts
    let unary := match op with
      | some op => Term.inspect op value
      | none => value
    match take [.word "instanceof",.word ctor] ts with
    | some ts => pure (.instanceOf unary (.binding ctor),ts)
    | none => pure (unary,ts)

def term := expression 12

theorem separate_source {args : List Datum} (ok : admitted args = true) :
    ∃ code texts params body, GeneratorMeta.Dynamic.compile args = some code ∧
      GeneratorMeta.Dynamic.strings args = some texts ∧
      GeneratorMeta.Dynamic.tokenize (GeneratorMeta.Dynamic.partition texts).1 = some params ∧
      GeneratorMeta.Dynamic.tokenize (GeneratorMeta.Dynamic.partition texts).2 = some body ∧
      GeneratorMeta.Dynamic.parameters 16 params = some code.parameters ∧
      GeneratorMeta.Dynamic.body body = some code.body ∧
      code.parameters.all safeName = true ∧
      (code.body = .empty ∨ ∃ x, code.body = .discard x ∧ safeName x = true) := by
  unfold admitted at ok
  cases parsed : GeneratorMeta.Dynamic.compile args with
  | none => rw [parsed] at ok; cases ok
  | some code =>
    rw [parsed] at ok
    obtain ⟨texts,params,body,a,b,c,d,e⟩ := GeneratorMeta.Dynamic.separate parsed
    dsimp only at ok
    rw [Bool.and_eq_true] at ok
    refine ⟨code,texts,params,body,rfl,a,b,c,d,e,ok.1,?_⟩
    have supported := ok.2
    cases h : code.body with
    | empty => exact Or.inl rfl
    | discard x => rw [h] at supported; exact Or.inr ⟨x,rfl,supported⟩
    | _ => rw [h] at supported; cases supported

end JsProof.Test262.AsyncMeta
