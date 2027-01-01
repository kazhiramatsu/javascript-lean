import FlowTemporalPairCompare

/-!
PlainYearMonth preserves the state from the month comparison.
Every other kind must execute both withCalendar calls, then compare
week results and finally default-unit results.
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

def prepare (strict : Bool) (r : Host) (c : Context) (s : Slot) (outer e : Env)
    (i j : ObjectId) (g : Env) : Plan S :=
  see strict outer (key "one") (.object s.left) <|
  seq (withISO strict r c s.first s.left i) <|
  choose fun f =>
  before (fun _ _ => Initialize strict e (key "oneISO") (.object i) f) <|
  see strict outer (key "two") (.object s.right) <|
  after (withISO strict r c s.second s.right j) fun _ _ =>
    Initialize strict f (key "twoISO") (.object j) g

theorem prepare_iff :
    Pass (prepare strict r c s outer e i j g) w a t b ↔
      TemporalPair.Prepare strict r c s outer e w a i j g t b := by
  rw [prepare,see_iff,seq_iff]
  constructor
  · rintro ⟨one,m,l,left,rest⟩
    obtain ⟨f,next⟩ := choose_iff.mp rest
    rw [before_iff,initialize_iff,see_iff,after_iff,withISO_iff,initialize_iff] at next
    exact ⟨m,l,f,one,withISO_iff.mp left,next⟩
  · rintro ⟨m,l,f,one,left,init,two,right,set⟩
    exact ⟨one,m,l,withISO_iff.mpr left,choose_iff.mpr ⟨f,before_iff.mpr
      ⟨initialize_iff.mpr init,see_iff.mpr ⟨two,after_iff.mpr
        ⟨withISO_iff.mpr right,initialize_iff.mpr set⟩⟩⟩⟩⟩

def tail (strict : Bool) (r : Host) (c : Context) (s : Slot) (outer e : Env) : Plan S :=
  if c.p.kind = .yearMonth then skip
  else choose fun i => choose fun j => choose fun f =>
    seq (prepare strict r c s outer e i j f) <|
    choose fun g =>
      seq (twice strict r c s outer i j true f g)
        (choose fun final => twice strict r c s outer i j false g final)

theorem tail_iff :
    Pass (tail strict r c s outer e) w a t b ↔
      TemporalPair.Tail strict r c s outer e w a t b := by
  rw [tail,TemporalPair.Tail]
  by_cases short : c.p.kind = .yearMonth
  · rw [ite_eq_left short,ite_eq_left short,skip_iff]
  rw [ite_eq_right short,ite_eq_right short,choose_iff]
  constructor
  · rintro ⟨i,first⟩
    obtain ⟨j,second⟩ := choose_iff.mp first
    obtain ⟨f,next⟩ := choose_iff.mp second
    obtain ⟨m,l,intro,rest⟩ := seq_iff.mp next
    obtain ⟨g,pair⟩ := choose_iff.mp rest
    obtain ⟨u,h,weeks,days⟩ := seq_iff.mp pair
    obtain ⟨last,fin⟩ := choose_iff.mp days
    exact ⟨i,j,f,m,l,g,u,h,last,prepare_iff.mp intro,twice_iff.mp weeks,twice_iff.mp fin⟩
  · rintro ⟨i,j,f,m,l,g,u,h,last,intro,weeks,days⟩
    exact ⟨i,choose_iff.mpr ⟨j,choose_iff.mpr ⟨f,seq_iff.mpr
      ⟨m,l,prepare_iff.mpr intro,choose_iff.mpr ⟨g,seq_iff.mpr
        ⟨u,h,twice_iff.mpr weeks,choose_iff.mpr ⟨last,twice_iff.mpr days⟩⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
