import Test262DescriptorMirrorStep

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open DescriptorScripts (Modes)

def mirror : Item → Bool
  | .regular (.act (.evaluate (.apply .descriptor ..))) => true
  | .regular (.declare _ (some (.apply .descriptor ..))) => true
  | .save _ ⟨.all _,_⟩ | .expect ⟨.all _,_⟩ _ | .throws _ => true
  | _ => false

def observes : Item → Bool
  | .regular s => DescriptorScripts.observes s
  | .expect .. | .throws _ => true
  | _ => false

-- A single expression statement can test normal completion of the
-- singular intrinsic on a primitive. Other scripts must also assert.
def selected (p : List Item) : Bool :=
  match p with
  | [.regular (.act (.evaluate (.apply .descriptor (.scalar _) _ _)))] => true
  | _ => p.any mirror && p.any observes

def Completes (strict helper : Bool) (p : List Item) :=
  ∃ final, Steps strict helper (start p) p final

def accepts (strict helper : Bool) (p : List Item) :=
  (run strict helper (start p) p).isSome

def check (m : Modes) (helper : Bool) (p : List Item) :=
  (!m.includes false || accepts false helper p) && (!m.includes true || accepts true helper p)

theorem accepts_iff {strict helper p} : accepts strict helper p = true ↔ Completes strict helper p := by
  unfold accepts
  constructor
  · intro ok
    cases exec : run strict helper (start p) p with
    | none => rw [exec] at ok;cases ok
    | some result => exact ⟨_,run_iff.mp exec⟩
  · rintro ⟨final,steps⟩
    rw [run_iff.mpr steps];rfl

theorem check_iff {m helper p} : check m helper p = true ↔
    ∀ strict, m.includes strict = true → Completes strict helper p := by
  rw [check,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨sloppy,strict⟩ mode included
    cases mode
    · rw [included] at sloppy; exact accepts_iff.mp sloppy
    · rw [included] at strict; exact accepts_iff.mp strict
  · intro ok
    have holds (mode) : (!m.includes mode || accepts mode helper p) = true := by
      cases flag : m.includes mode with
      | false => rfl
      | true => exact accepts_iff.mpr (ok mode flag)
    exact ⟨holds false,holds true⟩

end JsProof.Test262.DescriptorMirror
