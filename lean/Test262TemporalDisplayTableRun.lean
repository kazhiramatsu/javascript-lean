import Test262TemporalDisplayTableWalk

/-!
A per-receiver declaration outlives all the iterations. Execute the
final throwing call after the successful comparisons and the last
length read. All witnesses share a single monotonically extended heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

inductive Last (strict : Bool) (r : Realm) (fn : ObjectId) (d : Address) (ns : Names)
    (w : World S) : Option (String × Call) → World S → Prop where
  | done : Last strict r fn d ns w none w
  | call {name v j b t} {c : Call} :
      TemporalFractionalDigits.lookup name ns = some v →
      TemporalBuiltin.Bound strict name (d name) →
      Observed r fn w v (d name) c.query j b t →
      Last strict r fn d ns w (some (name,c)) t

variable {S : Type} {r : Realm} {w u t : World S} {f : Family} {strict : Bool}
  {fn i j a : ObjectId} {d : Address} {ns out : Names} {v : Payload} {x : Row} {m : Mode}

theorem finish {last} (live : Live r (site f) w) (clean : Pristine r fn w)
    (known : Known d strict r f w ns) (ok : tailOK ns last = true) :
    ∃ t, Last strict r fn d ns w last t ∧ w.extendsHeap t := by
  cases last with
  | none => exact ⟨_,.done,World.unchanged _⟩
  | some pair =>
    obtain ⟨name,c⟩ := pair
    rw [tailOK] at ok
    cases hit : TemporalFractionalDigits.lookup name ns with
    | none => rw [hit] at ok; cases ok
    | some value =>
      rw [hit] at ok
      obtain ⟨family,bind,saved⟩ := known name value hit
      obtain ⟨j,b,t,call,ext⟩ := TemporalFractionalDigits.invoke
        (by rw [family]; exact live) clean saved (q := c.query) ok
      exact ⟨_,.call hit bind call,ext⟩

def Executed (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (w t : World S) :=
  ∃ ns d cs a pre built start afterLoop,
    Introduced strict r p.family w initial [] p.declarations pre d ns ∧
    Built strict r d ns pre p.rows built cs ∧
    TemporalTypes.Literal r built (cs.map Cell.ref) a start ∧
    TemporalBuiltin.Bound strict "tests" a ∧
    Walk strict r fn p.mode p.loop a (cs.map Cell.ref).length start 0 cs afterLoop ∧
    Last strict r fn d ns afterLoop p.last t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r fn} {w : World S}, Live r (site p.family) w → Pristine r fn w →
    ∃ t, Executed strict r fn p w t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w live clean
  obtain ⟨bounds,head⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : bindings p.family [] p.declarations with
  | none => rw [hit] at head; cases head
  | some names =>
    rw [hit] at head
    obtain ⟨all,tail⟩ := Bool.and_eq_true_iff.mp head
    have empty : Known initial strict r p.family w [] := by intro name v h; cases h
    obtain ⟨pre,d,setup,known,e1⟩ := introduce live empty hit
    obtain ⟨built,cs,created,e2,len,hold⟩ := make (live.preserved e1) known all
    have small : (cs.map Cell.ref).length ≤ Arrays.maxLength := by
      rw [List.length_map,len]
      exact (of_decide_eq_true bounds).2
    obtain ⟨a,start,literal,available,e3⟩ := TemporalTypes.literal r built small
    have e := World.append e1 (World.append e2 e3)
    obtain ⟨afterLoop,iterations,e4⟩ := walk strict p.loop (live.preserved e)
      (clean.more e) available (fun c mem => (hold c mem).keep e3)
    have ext := World.append e e4
    obtain ⟨t,last,e5⟩ := finish (live.preserved ext) (clean.more ext)
      (known.keep (World.append e2 (World.append e3 e4))) tail
    exact ⟨t,names,d,cs,a,pre,built,start,afterLoop,setup,created,literal,
      TemporalBuiltin.bound _ _ _,iterations,last,World.append ext e5⟩

theorem realized {p : Program} (pass : Verified strict p) :
    ∃ r fn, ∃ w : World Unit, Live r (site p.family) w ∧ Pristine r fn w ∧
      ∃ t, Executed strict r fn p w t := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.family)
  exact ⟨r,fn,w,live,clean,pass live clean⟩

end JsProof.Test262.TemporalDisplayTable
