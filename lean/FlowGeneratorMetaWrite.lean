import FlowGeneratorMetaEval

/-!
The property helper probes an assignment and reads back the result,
even if the setter returned false. Restoration is conditional on the
original writable attribute. Configurable probes then delete the key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (Store poisonCall writeCheck trialValue deleteCheck)

def storeOp {A : Type} (op : Store → Option (Objects.Outcome Unit A)) :
    Code (Objects.Completion A) :=
  .read fun h => fetch (op h.heap) fun pair =>
    .write {h with heap := pair.2} (.done pair.1)

def set (i : ObjectId) (k : Key) (v : V) : Code (Objects.Completion Bool) :=
  storeOp fun heap => Objects.set poisonCall heap i k v (.object i) 1

def get (i : ObjectId) (k : Key) : Code (Objects.Completion V) :=
  storeOp fun heap => Objects.get poisonCall heap i k (.object i) 1

def restore (i : ObjectId) (k : Key) (v : V) (w : Bool) : Code Unit :=
  if w then
    (set i k v).bind fun
      | .normal true => .done ()
      | _ => .blocked "restore"
  else .done ()

def writer (i : ObjectId) (k : Key) (v : V) (w : Bool) : Code Unit :=
  fetch (trialValue v) fun trial => insist (!Properties.same v trial) <|
    (set i k trial).bind fun
      | .normal _ => (get i k).bind fun
          | .normal actual => insist (Properties.same actual trial == w) (restore i k v w)
          | _ => .blocked "read after assignment"
      | _ => .blocked "trial assignment"

def erase (i : ObjectId) (k : Key) (c : Bool) : Code Unit :=
  (storeOp fun heap => Properties.delete heap i k).bind fun
    | .normal _ => .read fun t => fetch (t.heap.node i) fun obj =>
        insist ((obj.own k).isNone == c) (.done ())
    | _ => .blocked "deletion probe"

def replaceHeap (s : World) (h : Store) : Unit × World := ((),{s with heap := h})

theorem store_eq {A : Type} (op : Store → Option (Objects.Outcome Unit A)) (s : World) :
    effect (storeOp op) s = (op s.heap).map (fun r => (r.1,{s with heap := r.2})) := by
  rw [storeOp,effect]
  cases op s.heap <;> rfl

theorem restore_eq (i : ObjectId) (k : Key) (v : V) (w : Bool) (s : World) :
    effect (restore i k v w) s = (do
      if w then
        let (.normal true,t) ← Objects.set poisonCall s.heap i k v (.object i) 1 | none
        return t
      return s.heap).map (replaceHeap s) := by
  cases w with
  | false => rfl
  | true =>
    rw [restore,ite_eq_left rfl,Flow.Linear.sequence,set,store_eq]
    dsimp only
    rcases Objects.set poisonCall s.heap i k v (.object i) 1 with _|⟨result,t⟩
    · rfl
    cases result with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem erase_eq (i : ObjectId) (k : Key) (c : Bool) (s : World) :
    effect (erase i k c) s = (deleteCheck s.heap i k c).map (replaceHeap s) := by
  rw [erase,Flow.Linear.sequence,store_eq,deleteCheck]
  rcases Properties.delete s.heap i k with _|⟨result,t⟩
  · rfl
  cases result with
  | normal b =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,effect]
    rcases t.node i with _|obj
    · rfl
    dsimp only [fetch]
    cases ((obj.own k).isNone == c) <;> rfl
  | _ => rfl

theorem writer_eq (i : ObjectId) (k : Key) (v : V) (w : Bool) (s : World) :
    effect (writer i k v w) s = (writeCheck s.heap i k v w).map (replaceHeap s) := by
  rw [writer,writeCheck]
  rcases trialValue v with _|trial
  · rfl
  dsimp only [fetch,Option.bind_eq_bind,Option.bind]
  cases (!Properties.same v trial) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.sequence,set,store_eq]
    rcases Objects.set poisonCall s.heap i k trial (.object i) 1 with _|⟨result,a⟩
    · rfl
    cases result with
    | normal b =>
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,get,store_eq]
      rcases Objects.get poisonCall a i k (.object i) 1 with _|⟨out,u⟩
      · rfl
      cases out with
      | normal actual =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        cases (Properties.same actual trial == w) with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,restore_eq]
          rfl
      | _ => rfl
    | _ => rfl

end JsProof.Test262.GeneratorMetaComposition
