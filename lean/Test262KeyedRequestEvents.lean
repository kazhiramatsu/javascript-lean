import Test262KeyedRequestState

/-!
Every callback branch records exactly one invocation. A rejected
request, an existing key and a direct insertion record none. The
record retains the actual receiver and argument list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

variable {s t : State} {x : String} {v self : V} {w : Write} {r : Reply}
  {args : List V} {b : Body} {d : Number}

theorem updated (ok : update s x v = some t) :
    KeyedTable.writable s.data .update x = true ∧
    t = {s with data := KeyedTable.assign s.data .update x v} := by
  obtain ⟨_,write,done⟩ := unpack ok
  cases done;exact ⟨guarded write,rfl⟩

theorem mutation (ok : mutate s w = some (r,t)) :
    ∃ id data, ObjectBox.lookup s.data.heap w.owner = some (.object id) ∧
      KeyedTable.Called s.data id (write w) r data ∧ t = {s with data := data} := by
  obtain ⟨_,found,more⟩ := unpack ok
  obtain ⟨⟨_,_⟩,invoked,done⟩ := unpack more
  cases done
  exact ⟨_,_,KeyedTable.bound_iff.mp found,KeyedTable.call_iff.mp invoked,rfl⟩

theorem mutates_before_throw {value : V} (ok : mutate s w = some (.normal value,t)) :
    changed s w .raises = some (raise t) :=
  repack ok rfl

theorem counter (ok : countThrow s x d = some (r,t)) :
    ∃ n a u, ObjectBox.lookup s.data.heap x = some (.primitive (.number n)) ∧
      Compound.BinaryArithmetic.sum n d = some a ∧ update s x (.primitive (.number a)) = some u ∧
      raise u = (r,t) := by
  obtain ⟨v,read,more⟩ := unpack ok
  cases v <;> try cases more
  rename_i value
  cases value <;> try cases more
  obtain ⟨_,sum,more⟩ := unpack more
  obtain ⟨_,write,done⟩ := unpack more
  exact ⟨_,_,_,read,sum,write,Option.some.inj done⟩

theorem checks {a n value} (ok : probe s self args a n value = some (r,t)) :
    self = .primitive a ∧ num args.length = Value.primitive n ∧
    leaf s value = some (ClassDefault.argument args,t) ∧ r = .normal .undef := by
  obtain ⟨_,receiver,more⟩ := unpack ok
  obtain ⟨_,arity,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,found,more⟩ := unpack more
  obtain ⟨_,eq,done⟩ := unpack more
  cases of_decide_eq_true (guarded eq)
  cases done
  exact ⟨of_decide_eq_true (guarded receiver),of_decide_eq_true (guarded arity),found,rfl⟩

theorem history_finish (s : State) (e : End) : (finish s e).2.history = s.history := by
  cases e <;> rfl

theorem history_body (ok : body s self args b = some (r,t)) : t.history = s.history := by
  cases b with
  | plain change e =>
    cases change with
    | none =>
      exact (congrArg (fun out : Response => out.2.history) (Option.some.inj ok)).symm.trans
        (history_finish _ _)
    | some w =>
      obtain ⟨⟨reply,u⟩,effect,done⟩ := unpack ok
      obtain ⟨_,_,_,_,rfl⟩ := mutation effect
      cases reply with
      | normal =>
        have h := congrArg (fun out : Response => out.2.history) (Option.some.inj done)
        exact h.symm.trans (history_finish _ _)
      | _ => cases done; rfl
  | probe a n value =>
    have found := (checks (s := s) (self := self) (args := args)
      (a := a) (n := n) (value := value) ok).2.2.1
    obtain ⟨⟨_,_⟩,_,done⟩ := unpack found
    cases done;rfl
  | countThrow x d =>
    obtain ⟨_,_,u,_,_,write,eq⟩ := counter (s := s) (x := x) (d := d) ok
    rw [(updated write).2] at eq
    cases eq;rfl
  | capture x =>
    obtain ⟨_,write,done⟩ := unpack ok
    cases done; rw [(updated write).2]

theorem called_once (ok : call s v self args = some (r,t)) :
    ∃ i b, v = .object i ∧ handler s i = some b ∧
      body (called s i self args) self args b = some (r,t) ∧
      t.history = ⟨i,self,args⟩ :: s.history := by
  cases v <;> try cases ok
  obtain ⟨_,found,done⟩ := unpack ok
  exact ⟨_,_,rfl,found,done,history_body done⟩

def Events (s : State) (q : Keyed.Insert.Request) (r : Keyed.Insert.Response State) : Prop :=
  match r.phase with
  | .rejected _ | .hit | .direct => r.store.history = s.history
  | _ => q.op = .computed ∧ ∃ i k, q.argument = .object i ∧
    Keyed.Insert.acceptedKey methods s q = some k ∧
    r.store.history = ⟨i,.undef,[k]⟩ :: s.history

theorem events {q out} (ok : Keyed.Insert.Executes methods s q out) : Events s q out := by
  cases ok with
  | receiver | weakKey | callback | hit => rfl
  | missing _ key _ _ action =>
    cases action with
    | direct => rfl
    | computed tag run finish =>
      obtain ⟨_,_,arg,_,_,count⟩ := called_once run
      cases finish <;> exact ⟨tag,_,_,arg,key,count⟩
end JsProof.Test262.KeyedRequest
