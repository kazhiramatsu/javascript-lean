import Test262FunctionNewSteps

/-!
Obtain observations by ordinary object operations. If an assertion expects a different value, the checking function rejects it. The closed-heap proof normalizes observations before comparing them, avoiding repeated reductions in each certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)

namespace Run

def spawn (call : Calls Unit) (t : Store) (i : ObjectId) (p : V) :
    Option (ObjectId × Store) := do
  let (.normal true,h) ← Objects.set call t i (key "prototype") p (.object i) 1 | none
  let (.normal (.object j),u) ← Base.construct call noop 0 i 1 h | none
  pure (j,u)

def inheritFrom (call : Calls Unit) (form : Form) (x : V) : Option (ObjectId × Store) := do
  let (.normal true,h) ← Objects.set call (proto form) 5 (key "type") x (.object 5) 3 | none
  let (id,t) := match form with
    | .declaration => (7,h)
    | .expression => ordinary h "__FACTORY" 0
  spawn call t id (.object 5)

def typeName (functions : List ObjectId) : V → Option V
  | .object id => some (if functions.contains id then str "function" else str "object")
  | .primitive (.number _) => some (str "number")
  | _ => none

def attr (p : Accessor.Where) (h : Accessor.Memory) : Option (Reading × Accessor.Memory) := do
  let desc ← Accessor.own h p.target p.whereKey
  let .data _ w e c := desc | none
  let t ← DescriptorScripts.verifyPresent h p.target p.whereKey desc (Accessor.expect w e c) false
  pure (.attributes w e c,t)

def preparedProbe (p : Accessor.Where) : Option (ObjectId × Accessor.Memory) := do
  let (.normal _,h) ← DescriptorScripts.applyFields .object Accessor.withBoth p.intrinsic p.whereKey
    Accessor.fields | none
  pure (ordinary h "fun" 0)

def present : V → Bool
  | .primitive .undef => false
  | _ => true

def execute (call : Calls Unit) (hooks : Calls Accessor.State) :
    Program → Option (List Reading)
  | .inheritField f x _ => do
    let (i,h) ← inheritFrom call f (string x)
    let parent ← Objects.Lineage.contains h i 5
    let (.normal v,_) ← Objects.get call h i (key "type") (.object i) 2 | none
    pure [.scalar (flag parent),.scalar v]
  | .noncallable x _ => do
    let (i,h) ← inheritFrom call .declaration (string x)
    let (.typeError,_) := requireCall [1,2,3,5,7] i h | none
    pure [.typeError]
  | .fallback _ n _ => do
    let (.normal true,h) ← Objects.set call (prepared "__FACTORY") 5 (key "prototype") (num n)
      (.object 5) 1 | none
    let (.normal z,u) ← Objects.get call h 5 (key "prototype") (.object 5) 1 | none
    let (.normal (.object i),t) ← Base.construct call noop 0 5 1 u | none
    pure [.scalar (← typeName [1,2,3,5] z),.scalar (flag (← Objects.Lineage.contains t i 0))]
  | .method _ s => do
    let (i,h) ← spawn call (shapeLiteral (string s)) 5 (.object 6)
    let (.normal v,t) ← Objects.get call h i (key "printShape") (.object i) 2 | none
    let (.normal result,_) ← printShape call t i | none
    pure [.scalar (flag (present v)),.scalar result]
  | .created _ => do
    let (.normal v,_) ← Objects.get call (prepared "__func") 5 (key "prototype") (.object 5) 1 | none
    pure [.scalar (flag (present v))]
  | .arity .. => do
    let (i,h) := ordinary (prepared "__func") "__gunc" 3
    let (.normal a,t) ← Objects.get call h 5 (key "length") (.object 5) 1 | none
    let (.normal b,_) ← Objects.get call t i (key "length") (.object i) 1 | none
    pure [.scalar a,.scalar b]
  | .metadata f _ => do
    let (.normal (.object p),h) ← Objects.get call (prepared f.localName) 5 (key "prototype")
      (.object 5) 1 | none
    let tag ← typeName [1,2,3,5] (.object p)
    let (.normal (.object i),t) ← Objects.get call h p (key "constructor") (.object p) 1 | none
    let ([],_) ← Objects.ForIn.run Objects.ForIn.still 6 t (Objects.ForIn.start p) | none
    pure [.scalar tag,.scalar (flag (i == 5)),.scalar (flag false)]
  | .lineage => do
    let a := prepared "__func"
    let first ← Objects.Lineage.contains a 5 1
    let (j,b) := ordinary a "__gunc" 0
    pure [.scalar (flag first),.scalar (flag (← Objects.Lineage.contains b j 1))]
  | .constructor .. => do
    let (i,h) ← preparedProbe .constructor
    let (.normal (.object p),t) ← Objects.get hooks h i (key "prototype") (.object i) 1 | none
    let (.normal v,u) ← Objects.get hooks t p (key "constructor") (.object p) 1 | none
    let (d,f) ← attr .constructor u
    let sentinel ← DescriptorScripts.lookup f "data"
    pure [.scalar (← typeName [1,2,3,5,7,i] v),d,.scalar sentinel]
  | .prototype n .. => do
    let (i,h) ← preparedProbe .prototype
    let (.normal (.object p),t) ← Objects.get hooks h i (key "prototype") (.object i) 1 | none
    let (.normal (.primitive .undef),u) ← Objects.get hooks t p (.symbol 1) (.object p) 2 | none
    let (d,f) ← attr .prototype u
    let sentinel ← DescriptorScripts.lookup f "data"
    let (.normal true,_) ← Objects.Deletion.remove f 1 (key "prototype") | none
    pure [.scalar (flag (decide (Objects.Value.object p ≠ num n))),.scalar (str "[object Object]"),d,
      .scalar sentinel]

theorem outputs (p : Program) (call hooks) : execute call hooks p = some p.actual := by
  cases p with
  | inheritField f _ _ => cases f <;> rfl
  | _ => rfl

theorem equivalent {p : Program} (call hooks) :
    check p = true ↔ execute call hooks p = some p.required := by
  rw [outputs,Option.some.injEq]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

end Run

end JsProof.Test262.FunctionNew
