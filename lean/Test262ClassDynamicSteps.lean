import Test262ClassDynamicGenerator

/-!
Two calls of next advance one iterator and read the exact value property
of each fresh result object. The multiplication is reached on the second
call. Completion on a further resume cannot duplicate either yield.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def steps (r : Result) (arg x y : Nat) : Option Graph := do
  let i ← begin r
  let (a,j) ← resume r.code arg i
  guard (decide (a = num x))
  let (b,k) ← resume r.code arg j
  guard (decide (b = num y))
  return k.graph

def Steps (r : Result) (arg x y : Nat) (t : Graph) :=
  ∃ i j k, Started r i ∧ Resumed r.code arg i (num x) j ∧
    Resumed r.code arg j (num y) k ∧ t = k.graph

variable {r : Result} {code : Code} {arg x y : Nat} {i j : Iterator} {t : Graph} {v : V}

theorem steps_iff : steps r arg x y = some t ↔ Steps r arg x y t := by
  constructor
  · intro ok
    obtain ⟨_,initial,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,first,ok⟩ := unpack ok
    obtain ⟨_,one,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,second,ok⟩ := unpack ok
    obtain ⟨_,two,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded one)] at first
    rw [of_decide_eq_true (guarded two)] at second
    exact ⟨_,_,_,begin_iff.mp initial,resume_iff.mp first,resume_iff.mp second,rfl⟩
  · rintro ⟨_,_,_,made,first,second,rfl⟩
    exact repack (begin_iff.mpr made) (repack (resume_iff.mpr first)
      (repack (x := ()) (by rw [decide_eq_true rfl];rfl) (repack (resume_iff.mpr second)
        (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))))

theorem Resumed.exact (step : Resumed code arg i v j) :
    i.id = j.id ∧ ∃ done, Emits code arg i.phase ⟨v,j.phase,done⟩ := by
  obtain ⟨_,_,e,_,emitted,same,_,value⟩ := step
  have read := output_value i e
  rw [same] at read
  have eq := (get_iff.mp read.1).symm.trans (get_iff.mp value)
  cases eq
  cases same
  exact ⟨rfl,e.done,emitted⟩

theorem Steps.yields (run : Steps r arg x y t) :
    ∃ first second n, r.code.body = .pair first second n ∧
      argument r.code arg first = some (num x) ∧
      Multiplied r.code arg second n (num y) ∧
      Emits r.code arg .after ⟨.undef,.done,true⟩ ∧ Emits r.code arg .done ⟨.undef,.done,true⟩ := by
  obtain ⟨i,j,k,⟨_,_,_,rfl⟩,one,two,_⟩ := run
  obtain ⟨_,_,first⟩ := one.exact
  obtain ⟨_,_,second⟩ := two.exact
  generalize j.phase = phase at first second
  generalize k.phase = final at second
  cases first with
  | first code read =>
    cases second with
    | second also product =>
      cases code.symm.trans also
      exact ⟨_,_,_,code,read,product,.finish,.exhausted⟩
end JsProof.Test262.ClassDynamic
