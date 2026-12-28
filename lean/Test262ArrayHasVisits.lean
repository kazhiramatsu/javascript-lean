import Test262ArrayHasOffset

/-!
A successful full miss in this restricted world has one negative
HasProperty trap per scheduled key and no indexed Get. The target
and handler remain fixed while the event list grows.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

inductive Trace : Memory → List Nat → Memory → Prop where
  | nil : Trace h [] h
  | step : Asked h (indexKey k) t → Trace t ks u → Trace h (k::ks) u

variable {h t : Memory} {p : Program} {i k pos : Nat} {m : Method}
  {got : Objects.Completion (Option V)} {v : V} {q : Query Events}
  {tr : Trail Events} {ks : List Nat}

theorem forbidden (h : Memory) (i : ObjectId) (small : k < Arrays.maxLength) :
    readLength h i (indexKey k) = none := by
  cases result : readLength h i (indexKey k) with
  | none => rfl
  | some => exact False.elim (Arrays.indexKey_not_length small (own_read result).2.1)

theorem only_has (small : k < Arrays.maxLength)
    (hit : ArraySearch.probe (ops p) m h i k = some (got,t))
    (skip : ArraySearch.decideStep m v k got = none) :
    Asked h (indexKey k) t := by
  have reject (u : Memory) : ArraySearch.read (ops p) u i (indexKey k) = none := by
    change (readLength u i (indexKey k)).map _ = _
    rw [forbidden _ _ small];rfl
  cases m with
  | includes =>
    rw [ArraySearch.includes_get,reject] at hit
    cases hit
  | indexOf | lastIndexOf =>
    obtain ⟨⟨result,u⟩,found,rest⟩ := Assign.bind_some_iff.mp hit
    cases result with
    | typeError | throwValue => cases rest;cases skip
    | normal yes =>
      cases yes with
      | false => cases rest;exact (asked found).2
      | true =>
        change ArraySearch.read (ops p) u i (indexKey k) = _ at rest
        rw [reject] at rest
        cases rest

theorem no_final_miss (hit : ArraySearch.decideStep m v k got = some (.normal none)) :
    False := by
  cases got with
  | normal x =>
    cases x with
    | some =>
      rw [ArraySearch.decideStep] at hit
      split at hit <;> cases hit
    | none => cases hit
  | _ => cases hit

theorem visits (active : q.ops = ops p) (small : q.window.length ≤ Arrays.maxLength)
    (ran : Visits q h pos tr) (miss : tr.result = .normal none) :
    Trace h tr.keys tr.heap := by
  induction ran with
  | done => exact .nil
  | stop _ _ stopped =>
    dsimp only at miss
    rw [miss] at stopped
    exact False.elim (no_final_miss stopped)
  | more live read no _ ih =>
    rw [ArraySearch.Query.atPosition,active] at read
    exact .step (only_has (Nat.lt_of_lt_of_le (ArraySearch.Window.within live) small)
      read no) (ih miss)

theorem Trace.events (s : Trace h ks t) :
    t.nodes = h.nodes ∧ t.extra = (ks.map indexKey).reverse ++ h.extra := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | step asked _ ih =>
    obtain ⟨_,_,_,_,rfl⟩ := asked
    refine ⟨ih.1,?_⟩
    rw [ih.2,List.map_cons,List.reverse_cons,List.append_assoc]
    rfl
end JsProof.Test262.ArrayHas
