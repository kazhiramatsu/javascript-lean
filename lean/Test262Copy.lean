import Test262CopyAssertions

/-! A complete positive script requires a prepared initial realm, a fresh
literal built through all its entries, a callback observing exactly that
identity, and the matching final counter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Objects Values

def Evaluates (s : Statement) (after : Realm) : Prop :=
  ∃ h id t, Prepared initial s.setup h ∧ Builds h s.entries id t ∧
    Checked (remember t "obj" id) s.body after

theorem execute_iff (s : Statement) (after : Realm) :
    execute s = some after ↔ Evaluates s after := by
  rw [execute,Assign.bind_some_iff]
  constructor
  · rintro ⟨h,ready,rest⟩
    obtain ⟨⟨i,t⟩,built,tests⟩ := Assign.bind_some_iff.mp rest
    exact ⟨h,i,t,(setup_iff _ _ _).mp ready,(literal_iff _ _ _ _).mp built,
      (tests_iff _ _ _).mp tests⟩
  · rintro ⟨h,i,t,ready,built,tests⟩
    exact ⟨h,(setup_iff _ _ _).mpr ready,Assign.bind_some_iff.mpr
      ⟨(i,t),(literal_iff _ _ _ _).mpr built,(tests_iff _ _ _).mpr tests⟩⟩

theorem Evaluates.deterministic {s : Statement} {a b : Realm}
    (x : Evaluates s a) (y : Evaluates s b) : a = b :=
  Option.some.inj (((execute_iff _ _).mpr x).symm.trans ((execute_iff _ _).mpr y))

def Successful (profile : Profile) (s : Statement) : Prop :=
  helpers profile s.body = true ∧ accepts s.form = true ∧
    (∃ final, Evaluates s final) ∧ 0+s.bump = s.expected

theorem successful_iff (profile : Profile) (s : Statement) :
    s.check profile = true ↔ Successful profile s := by
  simp only [Statement.check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨used,form⟩,ok⟩,count⟩
    cases run : execute s with
    | none => rw [run] at ok; cases ok
    | some final => exact ⟨used,form,⟨final,(execute_iff _ _).mp run⟩,count⟩
  · rintro ⟨used,form,⟨final,done⟩,count⟩
    rw [(execute_iff _ _).mpr done]
    exact ⟨⟨⟨used,form⟩,rfl⟩,count⟩

def Completes (profile : Profile) (ss : List Statement) : Prop :=
  ∃ s, ss = [s] ∧ Successful profile s

theorem completes_iff (profile : Profile) (ss : List Statement) :
    check profile ss = true ↔ Completes profile ss := by
  constructor
  · intro ok
    match ss with
    | [] | _ :: _ :: _ => cases ok
    | [s] => exact ⟨s,rfl,(successful_iff _ _).mp ok⟩
  · rintro ⟨s,rfl,passed⟩
    exact (successful_iff _ _).mpr passed

theorem profile_unique {p q : Profile} {ss : List Statement}
    (first : Completes p ss) (second : Completes q ss) : p = q := by
  obtain ⟨s,rfl,pass⟩ := first
  obtain ⟨_,eq,ok⟩ := second
  cases eq
  exact helpers_unique pass.1 ok.1

def Pass (profile : Profile) (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strictMode effective ts ∧ parse ts = some ss ∧
    ss ≠ [] ∧ Completes profile ss

theorem pass {profile : Profile} {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check profile ss = true) (strictMode : Bool) :
    Pass profile strictMode (script strictMode src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strictMode,parsed,nonempty,(completes_iff profile ss).mp ok⟩

end JsProof.Test262.CopyScripts
