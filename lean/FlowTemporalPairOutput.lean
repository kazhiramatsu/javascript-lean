import FlowTemporalPairTail

/-!
Recover the concrete calendar changes and newly allocated objects
after the ISO comparisons. A YearMonth pair bypasses this suffix.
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

def isoCopy (r : Host) (c : Context) (v : DateValue) (tag : Option Civil.System)
    (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  let (j,t) ← w.create r.prototype (v.payload c.p.kind)
  return (t, TemporalPair.mark a j tag)

theorem copy_image (ok : TemporalPair.FreshCopy r c v tag w a j t b) :
    isoCopy r c v tag w a = some (t,b) := by
  rw [isoCopy,ok.create,ok.tagged]
  rfl

def returnedImage (r : Host) (c : Context) (v z : DateValue) (tag : Option Civil.System)
    (week : Bool) (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  let (u,l) ← isoCopy r c z tag (TemporalPair.prepare r w week) a
  let (_,t) ← u.create (fun _ => r.durationProto) (.duration (TemporalPair.delta c week v z))
  return (t,l)

theorem returned_image (ok : TemporalPair.Returned strict r c v z tag i j w a week id t b) :
    returnedImage r c v z tag week w a = some (t,b) := by
  obtain ⟨_,_,_,_,copy,_,_,_,_,_,create,_⟩ := ok.calculation
  exact Assign.bind_some_iff.mpr ⟨_,copy_image copy,Assign.bind_some_iff.mpr ⟨_,create,rfl⟩⟩

def twiceImage (r : Host) (c : Context) (s : Slot) (week : Bool)
    (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  let (m,l) ← returnedImage r c s.first s.second (some c.p.system) week w a
  returnedImage r c s.first s.second none week m l

theorem twice_image (ok : TemporalPair.Twice strict r c s outer i j week e w a g t b) :
    twiceImage r c s week w a = some (t,b) := by
  obtain ⟨_,_,_,_,_,_,_,_,original,_,_,_,copy,_,_⟩ := ok
  exact Assign.bind_some_iff.mpr ⟨_,returned_image original,returned_image copy⟩

def tailImage (r : Host) (c : Context) (s : Slot) (w : World S) (a : Calendars) :
    Option (World S × Calendars) :=
  if c.p.kind = .yearMonth then some (w,a) else do
    let (m,h) ← isoCopy r c s.first none w a
    let (u,l) ← isoCopy r c s.second none m h
    let (v,d) ← twiceImage r c s true u l
    twiceImage r c s false v d

theorem tail_image (ok : Pass (tail strict r c s outer e) w a t b) :
    tailImage r c s w a = some (t,b) := by
  rw [tail_iff,TemporalPair.Tail] at ok
  rw [tailImage]
  by_cases short : c.p.kind = .yearMonth
  · rw [ite_eq_left short] at ok ⊢
    rw [ok.1,ok.2]
  rw [ite_eq_right short] at ok ⊢
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,one,_,_,two,_⟩,weeks,days⟩ := ok
  exact Assign.bind_some_iff.mpr ⟨_,copy_image one.output,Assign.bind_some_iff.mpr
    ⟨_,copy_image two.output,Assign.bind_some_iff.mpr ⟨_,twice_image weeks,twice_image days⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
