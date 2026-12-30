import Test262TemporalMonthCapObserve

/-!
Each call allocates a new property bag, an options object only
when supplied, and a result. Preserve earlier payloads and establish
non-aliasing before any equals observation or RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}
variable {v : Date} {fs : Enumerate.Fields} {mode : Mode}

def From (strict : Bool) (r : Realm) (w : World S) (fs : Enumerate.Fields) (mode : Mode)
    (v : Date) (j : ObjectId) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn site.target ∧
    ∃ u z, LiteralObject r w fs u ∧ OptionsObject r u mode z ∧ w.extendsHeap z ∧
      World.Created z r.prototype (.monthDay v) j t ∧ Instance r t j v

theorem make (strict : Bool) (live : Live r site w) (mode : Mode)
    (argsOK : TagOrder.ordinary fs) (valid : (Payload.monthDay v).valid) :
    ∃ j t, From strict r w fs mode v j t ∧ w.extendsHeap t := by
  obtain ⟨u,data,e⟩ := literal r w argsOK
  obtain ⟨z,opts,f⟩ := option r u mode
  obtain ⟨j,t,_,made⟩ := World.created z r.prototype valid
  have ex := World.append e f
  have copy := made
  obtain ⟨_,_,node,slot,brand,_,kept⟩ := copy
  exact ⟨j,t,⟨live.resolved strict,u,z,data,opts,ex,made,node,slot,brand⟩,World.append ex kept⟩

theorem saved (old : Instance r w i v) (ex : w.extendsHeap t) : Instance r t i v := by
  have preserved := ex.2 _ _ old.1
  have slot := preserved.2.trans old.2.1
  exact ⟨preserved.1,slot,by rw [World.slots,slot]; rfl⟩

theorem distinct {strict : Bool} (old : Instance r w i v) (created : From strict r w fs mode v j t) :
    i ≠ j := by
  obtain ⟨_,_,_,_,kept,make,_⟩ := created.2
  intro h
  have fresh := make.2.1
  rw [← h,(kept.2 _ _ old.1).1] at fresh
  contradiction

inductive Early (strict : Bool) (r : Realm) (s : Civil.System) (xs : List Period) (a : Entry) :
    World S → List Query → World S → Prop where
  | done {w : World S} : Early strict r s xs a w [] w
  | next {q : Query} {rest : List Query} {v : Date} {j : ObjectId} {w u t : World S} :
    InputCode s a q → Resolution s xs a.code q.day 1972 v →
    From strict r w (args s a q) .implicit v j u → Early strict r s xs a u rest t →
    Early strict r s xs a w (q::rest) t

theorem early {qs : List Query} (strict : Bool) (live : Live r site w) (full : Complete s xs)
    (ok : qs.all (checkFirst s xs a)) : ∃ t, Early strict r s xs a w qs t ∧ w.extendsHeap t := by
  induction qs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons q rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨data,code,v,yes⟩ := initial full ok.1
    obtain ⟨j,u,step,ex⟩ := make strict live .implicit data yes.chosen.stored
    obtain ⟨t,tail,kept⟩ := ih (live.preserved ex) ok.2
    exact ⟨t,.next code yes step tail,World.append ex kept⟩

end JsProof.Test262.TemporalMonthCap
