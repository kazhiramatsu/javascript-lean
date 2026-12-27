import Test262ClassAccessorKeysCalls

/-!
Immediate getter checks and one iteration followed by break differ in
where the observed value is saved. The setter must write the specified
outer cell before the final assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

def capture (loop : Bool) (h : World) (v : V) :=
  if loop then put h "value" v else h

def observe (p : Program) (s : Stage) (loop : Bool) : Option World := do
  let _ ← handle s p.read.site .getter
  let h := capture loop s.heap (literal p.getter.result)
  let observed := if loop then ObjectBox.lookup h "value" else some (literal p.getter.result)
  let v ← observed
  guard (decide (v = literal p.read.text))
  return h

def Observed (p : Program) (s : Stage) (loop : Bool) (h : World) :=
  ∃ fn, Handled s p.read.site .getter fn ∧
  Get (call p s) s.heap (p.read.site.selected s) p.read.site.key
    (.object (p.read.site.selected s)) s.heap.nodes.length (.normal (literal p.getter.result),s.heap) ∧
  h = capture loop s.heap (literal p.getter.result) ∧
  (if loop then ObjectBox.lookup h "value" else some (literal p.getter.result)) =
    some (literal p.read.text)

def assign (p : Program) (s : Stage) : Option World := do
  let _ ← handle s p.write.site .setter
  let h := put s.heap p.keys.slot (literal p.write.text)
  let v ← ObjectBox.lookup h p.keys.slot
  guard (decide (v = literal p.saved))
  return h

def Assigned (p : Program) (s : Stage) (h : World) :=
  ∃ fn, Handled s p.write.site .setter fn ∧
  Objects.Set (call p s) s.heap (p.write.site.selected s) p.write.site.key
    (literal p.write.text) (.object (p.write.site.selected s)) s.heap.nodes.length (.normal true,h) ∧
  h = put s.heap p.keys.slot (literal p.write.text) ∧
  ObjectBox.lookup h p.keys.slot = some (literal p.saved)

variable {p : Program} {s : Stage} {loop : Bool} {h : World}

theorem observed_iff : observe p s loop = some h ↔ Observed p s loop h := by
  constructor
  · intro ok
    obtain ⟨_,known,ok⟩ := unpack ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨_,test,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded test)] at seen
    exact ⟨_,handle_iff.mp known,(handle_iff.mp known).get p,rfl,seen⟩
  · rintro ⟨_,known,_,rfl,seen⟩
    exact repack (handle_iff.mpr known) (repack seen
      (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))

theorem assigned_iff : assign p s = some h ↔ Assigned p s h := by
  constructor
  · intro ok
    obtain ⟨_,known,ok⟩ := unpack ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨_,test,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded test)] at seen
    exact ⟨_,handle_iff.mp known,(handle_iff.mp known).set p _,rfl,seen⟩
  · rintro ⟨_,known,_,rfl,seen⟩
    exact repack (handle_iff.mpr known) (repack seen
      (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))

theorem Observed.immediate (a : Observed p s false h) :
    h = s.heap ∧ p.getter.result = p.read.text := by
  obtain ⟨_,_,_,rfl,test⟩ := a
  change some (literal _) = _ at test
  exact ⟨rfl,Datum.text.inj (Value.primitive.inj (Option.some.inj test))⟩
end JsProof.Test262.ClassAccessorKeys
