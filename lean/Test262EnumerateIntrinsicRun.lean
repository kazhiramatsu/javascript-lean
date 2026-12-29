import ObjectEnumerateTag
import Test262Descriptor

/-! Ordinary global Array is configurable and writable. Its replacement
is visible to Script code while the intrinsic array factory remains
unchanged. Bare function identities are opaque in this projection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateIntrinsic
open Objects Values DescriptorScripts
open Objects.Enumerate (NameList)

inductive Install where
  | declaration | assignment (message : Text)
  deriving Repr, Lean.ToExpr

structure Item where
  setup : Install
  literal : DescriptorScripts.Expr
  op : NameList
  expected : Text
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

def arrayKey := Key.string (Assignments.ascii "Array")
def global := normalObject.put arrayKey (.data (.object 2) true false true)
def replacement := Objects.Value.object 4

-- %Object.prototype%, %Array.prototype%, %Array%, the ordinary global
-- and the newly created function. The input has no observable means
-- of reading the function's own properties or hidden bindings.
def start : Store := ⟨[{},Arrays.build (some root) 0 [],normalObject,global,normalObject],
  {arrays := [1]}⟩

def definition := Objects.Properties.Fields.full (.data replacement true true false)

def prepare : Install → Option Store
  | .assignment _ => do
    let (.normal (.object 2),h) ← get invoke start 3 arrayKey (.object 3) 5 | none
    return h
  | .declaration => do
    let o ← Objects.Properties.define global arrayKey definition
    return start.setNode 3 o

def install (setup : Install) : Option Store := do
  let h ← prepare setup
  let (.normal true,t) ← Objects.set invoke h 3 arrayKey replacement (.object 3) h.nodes.length | none
  return t

inductive Prepared : Install → Store → Prop where
  | assigned : Objects.Get invoke start 3 arrayKey (.object 3) 5 (.normal (.object 2),h) →
      Prepared (.assignment message) h
  | declared : Objects.Properties.Applied global arrayKey definition o →
      Prepared .declaration (start.setNode 3 o)

def Installed (setup : Install) (t : Store) : Prop :=
  ∃ h, Prepared setup h ∧
    Objects.Set invoke h 3 arrayKey replacement (.object 3) h.nodes.length (.normal true,t)

theorem installed {setup t} (ok : install setup = some t) : Installed setup t := by
  unfold install at ok
  obtain ⟨h,prep,set⟩ := Assign.bind_some_iff.mp ok
  have ready : Prepared setup h := by
    cases setup with
    | assignment m =>
      change some start = some h at prep
      cases prep
      exact .assigned (get_iff.mpr rfl)
    | declaration =>
      unfold prepare at prep
      obtain ⟨o,done,eq⟩ := Assign.bind_some_iff.mp prep
      cases eq
      exact .declared (Objects.Properties.define_iff.mp done)
  obtain ⟨⟨out,u⟩,write,finish⟩ := Assign.bind_some_iff.mp set
  cases out with
  | normal b =>
    cases b
    · cases finish
    cases finish
    exact ⟨h,ready,set_iff.mpr write⟩
  | _ => cases finish

def factory : Arrays.Factory State :=
  ⟨some 1,fun i s => {s with arrays := i :: s.arrays}⟩

def tag : Tagging.Operations State :=
  {realm := ⟨root,fun _ => none,fun s _ _ => s⟩
   brands := ⟨fun h i => h.extra.arrays.contains i,fun _ _ => .ordinary⟩
   slots := fun _ _ => {}
   get := fun h i k v => Objects.get invoke h i k v h.nodes.length}

def ops := Objects.Enumerate.ordinary factory invoke Assign.noBox

def arrayText := Tagging.surround (Tagging.ascii "Array")

def execute (p : Item) : Option Unit := do
  let h ← install p.setup
  let (.object x,u) ← checkValue h p.literal | none
  let _ ← u.node x
  let out ← Objects.Enumerate.run ops u p.op.method (.object x)
  let .normal i := out.result | none
  let (.normal .undef,_) ← tag.get out.heap i Tagging.tagKey (.object i) | none
  guard (Test262.Properties.same arrayText (.primitive (.text p.expected)))

def Derives (p : Item) : Prop :=
  ∃ h x u o out i t, Installed p.setup h ∧ checkValue h p.literal = some (.object x,u) ∧
    u.node x = some o ∧ out.result = .normal i ∧
    (∀ call box, Objects.Enumerate.Enumerates (Objects.Enumerate.ordinary factory call box)
      u p.op.method (.object x) out) ∧
    Tagging.Describes tag out.heap (.object i) (.normal arrayText,t) ∧
    Test262.Properties.same arrayText (.primitive (.text p.expected)) = true

theorem derived {p} (ok : execute p = some ()) : Derives p := by
  unfold execute at ok
  obtain ⟨h,globalSet,build⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,source,live⟩ := Assign.bind_some_iff.mp build
  cases v with
  | object x =>
    obtain ⟨o,node,run⟩ := Assign.bind_some_iff.mp live
    obtain ⟨out,done,rest⟩ := Assign.bind_some_iff.mp run
    cases result : out.result with
    | normal i =>
      rw [result] at rest
      obtain ⟨⟨found,t⟩,read,finish⟩ := Assign.bind_some_iff.mp rest
      cases found with
      | normal v =>
        cases v with
        | primitive d =>
          cases d with
          | undef =>
            refine ⟨h,x,u,o,out,i,t,installed globalSet,source,node,result,?_,?_,?_⟩
            · intro call box
              apply Objects.Enumerate.run_iff.mp
              rw [p.op.independent factory call invoke box Assign.noBox node]
              exact done
            · have made := (Objects.Enumerate.run_iff.mp done).array result
              apply made.tagged tag _ t read
              intro s
              change (i :: s.arrays).contains i = true
              rw [List.contains_cons]
              change (decide (i = i) || _) = true
              rw [decide_eq_true rfl]
              rfl
            · by_cases same : Test262.Properties.same arrayText (.primitive (.text p.expected)) = true
              · exact same
              · change guard (Test262.Properties.same arrayText (.primitive (.text p.expected))) = some () at finish
                simp only [guard,same] at finish
                cases finish
          | _ => cases finish
        | _ => cases finish
      | _ => cases finish
    | _ => rw [result] at rest; cases rest
  | _ => cases live

def check : Program → Bool
  | [p] => (execute p).isSome
  | _ => false

def Verified (ps : Program) : Prop := ∃ p, ps = [p] ∧ Derives p

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | nil => cases ok
  | cons q qs =>
    cases qs with
    | cons => cases ok
    | nil =>
      rw [check] at ok
      cases eq : execute q with
      | none => rw [eq] at ok; cases ok
      | some v => cases v; exact ⟨q,rfl,derived eq⟩

end JsProof.Test262.EnumerateIntrinsic
