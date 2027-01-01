import FlowTemporalPairCall

/-!
Years and months use distinct array iterators but share the same
mutable result cell. The TDZ is checked before initialization and the
first identity remains readable up to the second call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair
open TemporalPair.Locals (patternKeys fields firstFields firstResult secondFields storeResult)

def years (strict ym : Bool) (r : Host) (c : Context) (s : Slot) (target : Object)
    (outer : Env) (i : ObjectId) : Plan S :=
  let x := s.row.years
  before (fun _ _ => TemporalPlans.Trace (reserve strict (Locals.keys ym))
      ⟨target,[]⟩ () (Locals.start ym target)) <|
  see strict outer (key "yearsTest") (.object s.yearsId) <|
  seq (destructure strict true r s.yearsId (Locals.start ym target)
    (patternKeys ym) (fields ym x) (firstFields ym target x)) <|
  before (fun _ _ => (firstFields ym target x).read (.script strict) (key "result") = none) <|
    call strict true ym r c s outer year x (firstFields ym target x) (firstResult ym target x i) i

theorem years_iff :
    Pass (years strict ym r c s target outer i) w a t b ↔
    let x := s.row.years
    ∃ u, Locals.Opens strict ⟨target,[]⟩ (Locals.keys ym) (Locals.start ym target) ∧
      outer.read (.script strict) (key "yearsTest") = some (.object s.yearsId) ∧
      Locals.Pattern strict true r s.yearsId w (Locals.start ym target)
        (patternKeys ym) (fields ym x) u (firstFields ym target x) ∧
      (firstFields ym target x).read (.script strict) (key "result") = none ∧
      Called strict r c s outer u a year x i t b ∧
      (firstFields ym target x).initialize (key "result") (.object i) = some (firstResult ym target x i) ∧
      Locals.Reads strict ym (firstResult ym target x i) x i := by
  unfold years
  dsimp only
  rw [before_iff,reserve_iff,see_iff,seq_iff]
  constructor
  · rintro ⟨decl,read,u,l,pattern,next⟩
    obtain ⟨init,rfl⟩ := destructure_iff.mp pattern
    obtain ⟨tdz,step⟩ := before_iff.mp next
    exact ⟨u,decl,read,init,tdz,call_iff.mp step⟩
  · rintro ⟨u,decl,read,init,tdz,step⟩
    exact ⟨decl,read,u,_,destructure_iff.mpr ⟨init,rfl⟩,before_iff.mpr ⟨tdz,call_iff.mpr step⟩⟩

def months (strict ym : Bool) (r : Host) (c : Context) (s : Slot) (target : Object)
    (outer g : Env) (i j : ObjectId) : Plan S :=
  let x := s.row.years
  let y := s.row.months
  let e := secondFields ym target x y i
  see strict outer (key "monthsTest") (.object s.monthsId) <|
  seq (destructure strict false r s.monthsId (firstResult ym target x i)
    (patternKeys ym) (fields ym y) e) <|
  see strict e (key "result") (.object i) <|
    after (call strict false ym r c s outer month y e g j) fun _ _ => g = storeResult e j

theorem months_iff :
    Pass (months strict ym r c s target outer g i j) w a t b ↔
    let x := s.row.years
    let y := s.row.months
    let e := secondFields ym target x y i
    ∃ m, outer.read (.script strict) (key "monthsTest") = some (.object s.monthsId) ∧
      Locals.Pattern strict false r s.monthsId w (firstResult ym target x i)
        (patternKeys ym) (fields ym y) m e ∧
      e.read (.script strict) (key "result") = some (.object i) ∧
      Called strict r c s outer m a month y j t b ∧
      e.assign (.script strict) (key "result") (.object j) = some g ∧
      g = storeResult e j ∧ Locals.Reads strict ym g y j := by
  unfold months
  dsimp only
  rw [see_iff,seq_iff]
  constructor
  · rintro ⟨read,u,l,pattern,next⟩
    obtain ⟨write,rfl⟩ := destructure_iff.mp pattern
    rw [see_iff,after_iff,call_iff] at next
    obtain ⟨held,⟨step,edit,obs⟩,eq⟩ := next
    exact ⟨u,read,write,held,step,edit,eq,obs⟩
  · rintro ⟨u,read,write,held,step,edit,eq,obs⟩
    exact ⟨read,u,_,destructure_iff.mpr ⟨write,rfl⟩,see_iff.mpr
      ⟨held,after_iff.mpr ⟨call_iff.mpr ⟨step,edit,obs⟩,eq⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
