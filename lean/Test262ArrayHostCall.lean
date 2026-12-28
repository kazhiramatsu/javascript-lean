import Test262ArrayHostArguments

/-!
The operand is read before ToObject. Compare the returned Number
by SameValue for assert.sameValue and by strict equality for source
conjunctions. Any successful certificate implies a full search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

def ops := (IteratorCells.callback .undef).base

def Needle.read (h : Memory) : Needle → Option V
  | .literal d => some (.primitive d)
  | .member i => Indexed.read h source (indexKey i)
  | .identity id => some (.object id)

def resolved (h : Memory) (host : Host) (m : Method) :=
  let method := checkedField h arrayProto (key (methodName m)) (.object (methodRef m))
  match host with
  | .shadow _ => checkedField h source (key (methodName m)) (.object (methodRef m))
  | _ => checkedField h arrayCtor (key "prototype") (.object arrayProto) && method &&
      checkedField h (methodRef m) (key "call") (.object callId)

def Query.matches (q : Query) (v : V) :=
  if q.strict then GeneratorMeta.strict v (.primitive q.want)
  else Properties.same v (.primitive q.want)

def request (host : Host) (q : Query) (v : V) : Request :=
  ⟨q.method,receiver host,v,none⟩

def execute (host : Host) (q : Query) (h : Memory) : Option Memory := do
  guard (resolved h host q.method)
  let v ← q.needle.read h
  let (.normal answer,t) ← ArraySearch.Gap.run ops h (request host q v) | none
  guard (!t.extra.bad && q.matches answer)
  return t

def Searched (host : Host) (q : Query) (h t : Memory) :=
  resolved h host q.method = true ∧
    ∃ v answer, q.needle.read h = some v ∧
      (ArraySearch.Gap.run ops h (request host q v)).isSome = true ∧
      Replayed ops h (request host q v) (.normal answer,t) ∧
      (!t.extra.bad && q.matches answer) = true

variable {host : Host} {q : Query} {h t : Memory} {v : V} {i : Nat}

theorem plain_ops : Plain ops :=
  ⟨IteratorCells.invoke,IteratorCells.box,ops.convert,rfl⟩

theorem member_before_search (read : Needle.read h (.member i) = some v) :
    Get IteratorCells.invoke h source (indexKey i) (.object source) h.nodes.length
      (.normal v,h) := Indexed.get_data read _

theorem acted_iff : execute host q h = some t ↔ Searched host q h t := by
  constructor
  · intro ok
    obtain ⟨_,access,rest⟩ := unpack ok
    obtain ⟨_,read,rest⟩ := unpack rest
    obtain ⟨⟨status,u⟩,ran,last⟩ := unpack rest
    cases status with
    | normal =>
      obtain ⟨_,seen,done⟩ := unpack last
      cases done
      exact ⟨guarded access,_,_,read,by rw [ran];rfl,
        ArraySearch.Gap.run_sound plain_ops ran,guarded seen⟩
    | _ => cases last
  · rintro ⟨access,v,answer,read,present,run,seen⟩
    cases hit : ArraySearch.Gap.run ops h (request host q v) with
    | none => rw [hit] at present;cases present
    | some out =>
      have eq := ArraySearch.Gap.agreement (ArraySearch.Gap.run_sound plain_ops hit) run
      rw [eq] at hit
      rw [execute,access]
      dsimp only [Bind.bind,Option.bind]
      rw [read]
      dsimp only [Bind.bind,Option.bind]
      rw [hit]
      dsimp only
      rw [seen]
      rfl

theorem complete_search (ok : Searched host q h t) :
    ∃ v answer fuel, q.needle.read h = some v ∧ q.matches answer = true ∧
      ∀ n, fuel ≤ n →
        ArraySearch.invoke ops h (request host q v) n = some (.normal answer,t) := by
  obtain ⟨_,v,answer,read,_,run,seen⟩ := ok
  obtain ⟨fuel,all⟩ := ArraySearch.Gap.unabridged run
  exact ⟨v,answer,fuel,read,(Bool.and_eq_true_iff.mp seen).2,all⟩
end JsProof.Test262.ArrayHost
