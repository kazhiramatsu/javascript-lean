import Test262RegExpContext

/-! A flagless exec/test on a fresh unmodified receiver preserves all
preexisting heap nodes. A successful match may allocate a result array.
A failed match preserves the entire heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReuseFrame
open Objects
open Values (Text)
open RegExpSteps (ops)
open StringScripts (World)

def Preserves (h t : World) := ∀ j o, h.node j = some o → t.node j = some o

theorem trans (first : Preserves h t) (second : Preserves t u) : Preserves h u :=
  fun j o old => second j o (first j o old)

theorem cursor {h : World} (live : h.node i = some StringFlags.literal) :
    get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel =
      some (.normal (.primitive (.number .posZero)),h) := by
  change get _ h i _ _ 3 = _
  rw [Objects.get,search,live];rfl

theorem executed {h t : World} {p : Objects.RegExpContext.Rule}
    (state : p.header.stateful = false)
    (live : h.node i = some StringFlags.literal)
    (ok : Objects.RegExpContext.Executed ops p h i s (.normal a,t)) :
    Preserves h t ∧ (a = none → t = h) := by
  cases ok.2 with
  | normal read more =>
    have same := (get_iff.mp read).symm.trans (cursor live)
    cases same
    cases more with
    | normal converted hit =>
      have num := Strings.coerce_iff.mpr converted
      cases num
      obtain ⟨_,_,commit⟩ := hit
      rw [RegExpCore.Committed,state] at commit
      cases commit with
      | absent => exact ⟨fun _ _ node => node,fun _ => rfl⟩
      | found alloc =>
        cases alloc
        exact ⟨fun _ _ node => Heap.allocate_preserves node _,fun no => by cases no⟩

theorem preserved {h t : World} {p : Objects.RegExpContext.Rule} {s : Text}
    (state : p.header.stateful = false)
    (live : h.node i = some StringFlags.literal)
    (ran : RegExpContext.Invoked p i method (.text s) h (.normal a,t)) :
    Preserves h t ∧ (a = none → t = h) := by
  obtain ⟨_,_,input,_,result⟩ := ran.entered
  cases input with
  | value step _ =>
    have same := Conversion.Exotic.run_iff.mpr step
    cases same
    exact executed state live result

end JsProof.Test262.RegExpReuseFrame
