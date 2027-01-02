import FlowClassRegExpEscapeLoopCompare

/-! Look up methods on the primitive prototypes using the primitive as
    receiver. The expected hex digits come from codePointAt(0) and the
    two-digit radix conversion, independently of the escaping algorithm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeLoop.LoopFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (V fire fires allocate)
open RegExpEscape (Escaped escapeRefs Env)
open RegExpEscape.EscapeFlow (normal normal_iff)
open RegExpMatch.AccessFlow (path path_effect resolves)

open PrimitiveHome (key)

def requireRead (i : ObjectId) (k : Key) (receiver want : V) : Code World Unit :=
  (Flow.OrdinaryAccess.get fire i k receiver 2).bind fun
  | .normal v => expectTrue (decide (v = want))
  | _ => .blocked "abrupt method lookup"

theorem trusted {i k r v h} (read : Get getter h i k r 2 (.normal v,h)) {w} :
    Runs machine (requireRead i k r v) h () w ↔ w = h := by
  have seen := (Flow.OrdinaryAccess.get_iff fires i k r 2).mpr (Objects.get_iff.mp read)
  constructor
  · intro ran
    obtain ⟨c,u,get,next⟩ := Runs.bind_iff.mp ran
    cases Option.some.inj ((Flow.Linear.runs_iff.mp get).symm.trans (Flow.Linear.runs_iff.mp seen))
    exact ((Confirms.test ..).run.mp next).2
  exact fun eq => .bind seen ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,eq⟩)

def render (x : Text) : Code World Text :=
  (requireRead 8 (key "codePointAt") (.primitive (.text x)) (.object 13)).bind fun _ =>
    fetch (Text.codePointAt x 0) fun n =>
      (requireRead 9 (key "toString") (.primitive (.number (.ofNat n))) (.object 14)).bind fun _ =>
        if 16 ≤ n ∧ n < 256 then .done (twoDigits n) else .blocked "outside two-digit range"

theorem render_iff {x digits h} :
    Runs machine (render x) realm digits h ↔ (∃ n, Radix16 x digits n) ∧ h = realm := by
  rw [render,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,get,rest⟩
    cases (trusted (intrinsic.point x)).mp get
    cases point : Text.codePointAt x 0 with
    | none => rw [point] at rest; cases rest
    | some n =>
      rw [point,fetch,Runs.bind_iff] at rest
      obtain ⟨_,_,read,done⟩ := rest
      cases (trusted (intrinsic.radix _)).mp read
      by_cases size : 16 ≤ n ∧ n < 256
      · rw [ite_eq_left size] at done
        cases done
        refine ⟨rendered ?_,rfl⟩
        rw [base16,point]
        simp only [Option.bind_eq_bind,Option.bind_some,guard,size]
        rfl
      rw [ite_eq_right size] at done
      cases done
  rintro ⟨⟨n,r⟩,rfl⟩
  refine ⟨(),realm,(trusted (intrinsic.point x)).mpr rfl,?_⟩
  rw [Text.codePointAt_iff.mpr r.point,fetch,Runs.bind_iff]
  refine ⟨(),realm,(trusted (intrinsic.radix _)).mpr rfl,?_⟩
  rw [ite_eq_left ⟨r.low,r.high⟩,r.digits]
  exact .done

def point (template : Template) (x : Text) : Code World Unit :=
  (render x).bind fun digits =>
  (path escapeRefs).bind fun _ =>
  (normal x).bind fun out => expectTrue (decide (out = template.fill digits))

theorem point_iff {p x t} : Runs machine (point p x) realm () t ↔
    (∃ digits n, Radix16 x digits n ∧ Escaped x (p.fill digits)) ∧ t = realm := by
  constructor
  · intro ran
    obtain ⟨_,_,digits,r1⟩ := Runs.bind_iff.mp ran
    obtain ⟨⟨n,radix⟩,rfl⟩ := render_iff.mp digits
    obtain ⟨_,_,read,r2⟩ := Runs.bind_iff.mp r1
    obtain ⟨_,rfl⟩ := (path_effect ..).run.mp read
    obtain ⟨_,_,call,last⟩ := Runs.bind_iff.mp r2
    obtain ⟨seen,rfl⟩ := normal_iff.mp call
    obtain ⟨ok,eq⟩ := (Confirms.test ..).run.mp last
    cases of_decide_eq_true ok
    exact ⟨⟨_,n,radix,seen⟩,eq⟩
  rintro ⟨⟨digits,n,radix,seen⟩,eq⟩
  exact .bind (render_iff.mpr ⟨⟨n,radix⟩,rfl⟩)
    (.bind ((path_effect ..).run.mpr ⟨rfl,rfl⟩)
      (.bind (normal_iff.mpr ⟨seen,rfl⟩)
        ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,eq⟩)))

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
