import Test262JumpBlockState

/-!
A do statement always enters the body before comparing its constant zero condition. A named break is left for the corresponding enclosing label. Unlabelled breaks are consumed by the BreakableStatement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open JumpGroup (Atom)
open GeneratorMeta (unpack repack)
open TryLoop (Trace)
open TryFlow (closeLabel)

def label (name : String) (a : Act) : Act :=
  TryFlow.withLabel name (fun _ => a) []

def cycle (a : Act) (ls : List String) : TryLoop.Loop Store Atom :=
  ⟨fun _ => some false,TryLoop.adapt ls a,some⟩

def doZero (name : String) (a : Act) : Act :=
  TryFlow.withLabel name (fun ls => (cycle a ls).run 2 false .undef) []

theorem do_iff {name a s out} :
    doZero name a s = some out ↔
    ∃ n r, n ≤ 2 ∧ Trace (cycle a [name]) n false .undef s (r,out.2) ∧
      TryFlow.ClosedLabel name r out.1 := by
  obtain ⟨e,t⟩ := out
  rw [doZero,TryFlow.labelled_iff]
  constructor
  · rintro ⟨r,ok,closed⟩
    obtain ⟨n,short,ran⟩ := TryLoop.run_iff.mp ok
    exact ⟨n,r,short,ran,closed⟩
  · rintro ⟨n,r,short,ran,closed⟩
    exact ⟨r,TryLoop.run_iff.mpr ⟨n,short,ran⟩,closed⟩

theorem one_pass {a : Act} {s t slot} (h : a s = some (.normal slot,t)) (label : String) :
    doZero label a s = some (.normal (some (slot.getD .undef)),t) := by
  have body := TryLoop.routed (ls := [label]) h
  exact do_iff.mpr ⟨2,_,Nat.le_refl _,
    .more (x := slot.getD .undef) (t := t) (.more rfl body rfl rfl)
      (.done (.stopped rfl)),.normal⟩

theorem leave {a : Act} {s t slot} (label : String)
    (h : a s = some (.stop (some label) slot,t)) :
    doZero label a s = some (.normal (some (slot.getD .undef)),t) := by
  have body := TryLoop.routed (ls := [label]) h
  cases slot <;> exact do_iff.mpr ⟨1,_,by decide,
    .done (.exit (m := cycle a [label]) (s := s) (pre := false) rfl body rfl),.accepted⟩

theorem cross {a : Act} {s t slot} {target label : String}
    (other : target ≠ label) (h : a s = some (.stop (some target) slot,t)) :
    doZero label a s = some (.stop (some target) (some (slot.getD .undef)),t) := by
  have body := TryLoop.routed (ls := [label]) h
  cases slot <;> exact do_iff.mpr ⟨1,_,by decide,
    .done (.exit (m := cycle a [label]) (s := s) (pre := false) rfl body rfl),
    .passed (fun e => other (Option.some.inj e))⟩

theorem bare {a : Act} {s t slot} (label : String)
    (h : a s = some (.stop none slot,t)) :
    doZero label a s = some (.normal (some (slot.getD .undef)),t) := by
  have body := TryLoop.routed (ls := [label]) h
  exact do_iff.mpr ⟨1,_,by decide,
    .done (.exit (m := cycle a [label]) (s := s) (pre := false) rfl body rfl),.normal⟩

end JsProof.Test262.JumpBlock
