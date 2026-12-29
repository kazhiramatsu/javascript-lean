import Test262ReflectExtensibleCall

/-! Project %Reflect% to its standard string data properties. The
method table supplies the names and descriptors independently of
the requested observation. No symbol keys or inherited names are read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectExtensible
open Objects
open DescriptorScripts (Store normalObject)

def methods : Nat → Test262.Properties.Table → List (Key × Descriptor)
  | _,[] => []
  | i,entry::rest =>
    let site : Test262.Properties.Site := ⟨entry,.method⟩
    (.string (Assignments.ascii entry.key),site.descriptor i)::methods (i+1) rest

def holder : Object := {normalObject with properties := methods 2 Test262.Properties.reflect}
def ambient : Store :=
  ⟨{} :: holder :: Test262.Properties.reflect.map (fun _ => normalObject),{}⟩

def absent (key : Values.Text) :=
  search ambient 1 (.string key) 2 == some none

theorem absent_read {key : Values.Text} (ok : absent key = true) :
    Get DescriptorScripts.invoke ambient 1 (.string key) (.object 1) 2 (.normal .undef,ambient) :=
  ⟨none,search_iff.mpr (eq_of_beq ok),.absent⟩

def step (w : World) : Statement → Option World
  | .declare name spec => make w name spec
  | .prevent x c => prevent w x c
  | .extensible x b => do
    let i ← plain w x
    let (.normal actual,t) ← Integrity.ordinary.extensible w.heap i | none
    guard (actual == b)
    return {w with heap := t}
  | .defineFails x k => defineFails w x k
  | .changeFails x => changeFails w x
  | .has k b => do
    guard ((holder.own (.string k)).isSome == b)
    return w
  | .absent k => do
    guard (absent k)
    return w

def Step (h : World) (stmt : Statement) (t : World) : Prop :=
  match stmt with
  | .prevent x c => Prevented h x c t
  | _ => step h stmt = some t

theorem step_iff {h t : World} {stmt : Statement} : step h stmt = some t ↔ Step h stmt t := by
  cases stmt with
  | prevent => exact prevented_iff
  | _ => exact Iff.rfl

def observation : Statement → Bool
  | .declare .. | .prevent _ .discard => false
  | _ => true

def run : World → List Statement → Option World
  | h,[] => some h
  | h,c::cs => do run (← step h c) cs

inductive Steps : World → List Statement → World → Prop where
  | nil : Steps h [] h
  | more : Step h c t → Steps t cs u → Steps h (c::cs) u

theorem run_iff {h t : World} {p : List Statement} :
    run h p = some t ↔ Steps h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ReflectExtensible
