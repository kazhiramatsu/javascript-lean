import Test262TemporalChainTable

/-!
The entry array must contain the actual pairs allocated by Object.entries.
The names are not integer indices. Enumeration visits year2000 before year1,
independently of the numeric values in the nested bags.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

open Enumerate (ordinary item twoEvents Enumerates)

def via (r : Host) (w t : World S) (i j : ObjectId) (events : List Enumerate.Event) :=
  ∀ call, Enumerates (ordinary (factory r) call Assign.noBox) w.heap (.enumerable .entries)
    (.object i) ⟨.normal j,t.heap,events⟩

def Duo (r : Host) (w : World S) (x : ObjectId) (name : String) (v : ObjectId) :=
  ArrayAt r w x [str name,.object v]

inductive Entries (r : Host) (w : World S) (i a : ObjectId) :
    Option ObjectId → World S → Prop where
  | only {x j t}
      (events : via r w t i j (singleEvents i x j a))
      (outer : ArrayAt r t j [.object x])
      (pair : Duo r t x "year2000" a) : Entries r w i a none t
  | both {b x y j t}
      (events : via r w t i j (twoEvents i x y j firstKey lastKey (.object a) (.object b)))
      (outer : ArrayAt r t j [.object x,.object y])
      (first : Duo r t x "year2000" a) (second : Duo r t y "year1" b) :
      Entries r w i a (some b) t

variable {S : Type} {w : World S} {r : Host} {i a : ObjectId} {b : Option ObjectId}

theorem entries (seen : w.heap.node i = some (table r a b)) :
    ∃ t, Entries r w i a b t ∧ w.extendsHeap t := by
  obtain ⟨x,u,created,pair,e⟩ := two r w (str "year2000") (.object a)
  cases b with
  | none =>
    obtain ⟨j,t,out,arr,g⟩ := one r u (.object x)
    exact ⟨t,.only (fun call => single call seen created out) arr (pair.keep g),World.append e g⟩
  | some b =>
    obtain ⟨y,v,made,second,g⟩ := two r u (str "year1") (.object b)
    obtain ⟨j,t,out,arr,l⟩ := two r v (.object x) (.object y)
    have names : (table r a (some b)).ownKeys = [.string firstKey,.string lastKey] := by rfl
    have left : (table r a (some b)).own (.string firstKey) = some (.fresh (.object a)) := by rfl
    have right : (table r a (some b)).own (.string lastKey) = some (.fresh (.object b)) := by rfl
    refine ⟨t,.both ?_ arr ((pair.keep g).keep l) (second.keep l),World.append e (World.append g l)⟩
    exact fun call => Enumerate.two_entries (x := firstKey) (y := lastKey)
      call seen names left right created made out

end JsProof.Test262.TemporalChain
