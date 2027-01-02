import JModelIteratorLogAppend

/-!
Read the actual report array in index order. Enforce its prototype, exact numeric length, and the reader's forty-element cap before traversing it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAuditLog
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorStream (readItems readArray)

def items (i : ObjectId) : Nat → Nat → Code Memory (List V)
  | _,0 => .done []
  | j,n+1 => .read fun h =>
    fetch (staticRead h i (Assign.indexKey j)) fun x =>
      (items i (j+1) n).bind fun vs => .done (x :: vs)

theorem items_eq (i j n : Nat) (h : Memory) :
    effect (items i j n) h = (readItems h i j n).map fun vs => (vs,h) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [items,effect,Flow.Linear.lookup,readItems]
    cases staticRead h i (Assign.indexKey j) with
    | none => rfl
    | some x =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      cases readItems h i (j+1) n <;> rfl

def contents (i : ObjectId) : V → Code Memory (List V)
  | .primitive (.number size) =>
    match ArraySearch.truncate size with
    | .natural n => insist (decide (n ≤ 40) && size.strictEqual (.ofNat n)) (items i 0 n)
    | _ => .blocked "non-natural report length"
  | _ => .blocked "non-numeric report length"

def read (i : ObjectId) : Code Memory (List V) :=
  .read fun h => fetch (h.node i) fun o =>
    insist (decide (o.prototype = some IteratorTrace.arrayProto)) <|
      fetch (staticRead h i Assign.lengthKey) (contents i)

theorem read_eq (i : Nat) (h : Memory) :
    effect (read i) h = (readArray h i).map fun vs => (vs,h) := by
  rw [read,effect,Flow.Linear.lookup,readArray]
  cases h.node i with
  | none => rfl
  | some obj =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases decide (obj.prototype = some IteratorTrace.arrayProto) with
    | false => rfl
    | true =>
      change effect (fetch _ _) h = _
      rw [Flow.Linear.lookup]
      cases staticRead h i Assign.lengthKey with
      | none => rfl
      | some v =>
        cases v with
        | primitive d =>
          cases d with
          | number size =>
            dsimp only [Option.bind_eq_bind,Option.bind_some,contents]
            cases ArraySearch.truncate size with
            | natural n =>
              dsimp only
              cases decide (n ≤ 40) && size.strictEqual (.ofNat n) with
              | false => rfl
              | true => exact items_eq i 0 n h
            | _ => rfl
          | _ => rfl
        | _ => rfl

theorem read_iff : Ends (read i) h xs h ↔ readArray h i = some xs := by
  rw [relation,Flow.Linear.runs_iff,read_eq]
  cases readArray h i with
  | none => constructor <;> intro bad <;> cases bad
  | some vs => constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.JSCert.Registered.IteratorAuditLog
