import Test262TemporalPairCalls

/-!
The first binding pattern initializes the cells. The second assignment
pattern updates those same cells before the second call. Each helper
therefore reads the values from its own row of expected fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalBoundary (Block)
open TemporalMatrix (pattern)
open Locals (fields patternKeys Reads start firstFields firstResult secondFields storeResult)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}
variable {y : Entry Slot}

def Checks (strict : Bool) (r : Host) (c : Context) (s : Slot) (target : Object)
    (e : Env) (w : World S) (a : Calendars) (g : Env) (t : World S) (b : Calendars) :=
  let ym := c.p.kind == .yearMonth
  let x := s.row.years
  let z := s.row.months
  ∃ u i v l m j,
    Locals.Opens strict ⟨target,[]⟩ (Locals.keys ym) (start ym target) ∧
    e.read (.script strict) (key "yearsTest") = some (.object s.yearsId) ∧
    Locals.Pattern strict true r s.yearsId w (start ym target) (patternKeys ym) (fields ym x)
      u (firstFields ym target x) ∧
    (firstFields ym target x).read (.script strict) (key "result") = none ∧
    Called strict r c s e u a year x i v l ∧
    (firstFields ym target x).initialize (key "result") (.object i) = some (firstResult ym target x i) ∧
    Reads strict ym (firstResult ym target x i) x i ∧
    e.read (.script strict) (key "monthsTest") = some (.object s.monthsId) ∧
    Locals.Pattern strict false r s.monthsId v (firstResult ym target x i)
      (patternKeys ym) (fields ym z) m (secondFields ym target x z i) ∧
    (secondFields ym target x z i).read (.script strict) (key "result") = some (.object i) ∧
    Called strict r c s e m l month z j t b ∧
    (secondFields ym target x z i).assign (.script strict) (key "result") (.object j) = some g ∧
    g = storeResult (secondFields ym target x z i) j ∧ Reads strict ym g z j

theorem checks (outer : Block strict target y.item.bindings e)
    (ready : Ready r c.p w) (row : Stored r c a y w) :
    ∃ g t b, Checks strict r c y.item target e w a g t b ∧ Extension w a t b := by
  let ym := c.p.kind == .yearMonth
  let x := y.item.row.years
  let z := y.item.row.months
  obtain ⟨u,years,wu⟩ := pattern ready row.years
  rw [Locals.values] at years
  have uv := same wu a
  obtain ⟨i,v,h,call₁,first⟩ := called outer (ready.live.keep wu) (row.source.keep uv) row.both.1
  have wv := uv.trans first
  obtain ⟨m,months,vm⟩ := pattern (ready.keep wv.kept) (row.months.keep wv.kept)
  rw [Locals.values] at months
  have wm := wv.trans (same vm h)
  obtain ⟨j,t,b,call₂,second⟩ := called outer (ready.live.keep wm.kept) (row.source.keep wm) row.both.2.1
  obtain ⟨init,read₁⟩ := Locals.first strict ym target x i
  obtain ⟨held,write,read₂⟩ := Locals.second strict ym target x z i j
  exact ⟨_,t,b,⟨u,i,v,h,m,j,Locals.openAll strict ym target,
    (outer.read _ _ (.tail _ (.tail _ (.head _)))).1,
    Locals.pattern years (Locals.bind strict ym target x),Locals.unreadable strict ym target x,
    call₁,init,read₁,(outer.read _ _ (.tail _ (.tail _ (.tail _ (.head _))))).1,
    Locals.pattern months (Locals.change strict ym target x z i),held,call₂,write,rfl,read₂⟩,
    wm.trans second⟩

end JsProof.Test262.TemporalPair
