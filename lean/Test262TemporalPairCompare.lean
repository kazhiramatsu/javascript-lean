import Test262TemporalPairPrepare

/-!
Read the original and ISO results separately and compare the ten
fields of their duration slots. Labels are evaluated against the
original calendar even after the two result allocations.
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

def Equal (strict : Bool) (r : Host) (c : Context) (s : Slot) (f : Env)
    (w : World S) (a : Calendars) (week : Bool) (n k : ObjectId) (msg : Text) :=
  let d := delta c week s.first s.second
  f.read (.script strict) (key (results week)) = some (.object n) ∧
  f.read (.script strict) (key (results week ++ "ISO")) = some (.object k) ∧
  Label r c w a s.left s.first ∧ Label r c w a s.right s.second ∧
  msg = message s.first s.second week ∧
  DurationAt r d w n ∧ DurationAt r d w k ∧
  TemporalHelpers.Matches (.duration d) .duration (arguments d)

def Twice (strict : Bool) (r : Host) (c : Context) (s : Slot) (outer : Env)
    (i j : ObjectId) (week : Bool) (e : Env) (w : World S) (a : Calendars)
    (g : Env) (t : World S) (b : Calendars) :=
  ∃ n k f m l msg,
    outer.read (.script strict) (key "one") = some (.object s.left) ∧
    outer.read (.script strict) (key "two") = some (.object s.right) ∧
    Returned strict r c s.first s.second (some c.p.system) s.left s.right w a week n m l ∧
    Initialized (.script strict) e (key (results week)) (.object n) f ∧
    f.read (.script strict) (key "oneISO") = some (.object i) ∧
    f.read (.script strict) (key "twoISO") = some (.object j) ∧
    Returned strict r c s.first s.second none i j m l week k t b ∧
    Initialized (.script strict) f (key (results week ++ "ISO")) (.object k) g ∧
    Equal strict r c s g t b week n k msg

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem twice {outer : Env} {ks : List Key} (block : Block strict target s.bindings outer)
    (full : Full r c.p w) (kind : c.p.kind ≠ .yearMonth)
    (src : Source r c s w a) (ok : safe c s.first s.second)
    (both : Both r c s e w a i j) (week : Bool) (pending : Pending e (pairKeys week ++ ks)) :
    ∃ g t b, Twice strict r c s outer i j week e w a g t b ∧ Growth w a t b ∧
      Both r c s g t b i j ∧ Pending g ks := by
  obtain ⟨n,m,l,one,wm⟩ := returned strict full.ready.live kind
    (civil (r := r) (c := c) src.left) (civil (r := r) (c := c) src.right)
    src.first src.second ok week
  obtain ⟨f,first,more⟩ := pending.start (.script strict) (.object n)
  have left := first.keeps both.left
  have right := first.keeps both.right
  obtain ⟨k,t,b,two,mt⟩ := returned strict (full.ready.live.keep wm.kept) kind
    (both.first.keep wm) (both.second.keep wm) src.first src.second ok week
  obtain ⟨g,second,rest⟩ := more.start (.script strict) (.object k)
  have wt := wm.trans mt
  obtain ⟨aLabel,bLabel⟩ := labels (full.keep wt.kept) kind (src.keep wt.extension) ok
  exact ⟨g,t,b,⟨n,k,f,m,l,_,
    (block.read _ _ (.head _)).1,(block.read _ _ (.tail _ (.head _))).1,
    one,first,(left.read _).1,(right.read _).1,two,second,
    ((second.keeps first.now).read _).1,(second.now.read _).1,aLabel,bLabel,rfl,
    one.output.keep mt.kept,two.output,(suitable ok kind week).checked⟩,wt,
    ⟨both.first.keep wt,both.second.keep wt,second.keeps left,second.keeps right⟩,rest⟩

end JsProof.Test262.TemporalPair
