import ObjectResourceErrors

/-! ECMA-262 draft §7.5.4, restricted to a list of async-dispose
records. The absence of a method requests one eventual Await. A
synchronous throw by an ordinary async-dispose method bypasses its
Await. The adapter for a sync disposer instead returns a promise. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources

structure Cursor where
  todo : List Entry
  saved : Pending Value := .ok .undef
  needsAwait : Bool := false
  hasAwaited : Bool := false

inductive Next where
  | done (result : Pending Value)
  | wait (rest : Cursor)
  | call (method : Invocation) (wrapped : Bool) (rest : Cursor)

def consume (saved : Pending Value) (a : Bool) : List Entry → Bool → Next
  | [],n => if n && !a then .wait ⟨[],saved,false,true⟩ else .done saved
  | .awaitOnly :: rest,_ => consume saved a rest true
  | .wrapped f i :: rest,n => .call ⟨f,.object i,[]⟩ true ⟨rest,saved,n,a⟩
  | .use f i :: rest,n => .call ⟨f,.object i,[]⟩ false ⟨rest,saved,n,a⟩
  | .defer f :: rest,n => .call ⟨f,.undef,[]⟩ false ⟨rest,saved,n,a⟩
  | .adopt f v :: rest,n => .call ⟨f,.undef,[v]⟩ false ⟨rest,saved,n,a⟩

def next (c : Cursor) := consume c.saved c.hasAwaited c.todo c.needsAwait

inductive ReplyAction where
  | resumeNow (err : Value)
  | awaitValue (result : Pending Value)

/-- The sync wrapper discards a successful return value, including
a returned promise. It maps a direct exception to a rejection. -/
def reply (wrapped : Bool) : Pending Value → ReplyAction
  | .ok v => .awaitValue (.ok (if wrapped then .undef else v))
  | .error e => if wrapped then .awaitValue (.error e) else .resumeNow e

variable {S : Type}

def continueWith (proto : ObjectId) (c : Cursor) (result : Pending Value)
    (awaited : Bool) (h : State S) : Cursor × State S :=
  let (completion,u) := combine proto c.saved (result,h)
  ({c with saved := completion, hasAwaited := awaited || c.hasAwaited},u)

theorem no_await (r : Pending Value) :
    next ⟨[],r,false,false⟩ = .done r := rfl

theorem skip_nullish (n : Nat) (rest : List Entry) (r : Pending Value) (a : Bool) :
    next ⟨List.replicate n .awaitOnly ++ rest,r,true,a⟩ = next ⟨rest,r,true,a⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem exactly_one (n : Nat) (r : Pending Value) :
    let c : Cursor := ⟨[],r,false,true⟩
    next ⟨List.replicate (n+1) .awaitOnly,r,false,false⟩ = .wait c ∧ next c = .done r := by
  refine ⟨?_,rfl⟩
  rw [List.replicate_succ]
  exact (show next ⟨List.replicate n .awaitOnly,r,true,false⟩ = _ from by
    rw [← List.append_nil (List.replicate n Entry.awaitOnly),skip_nullish]; rfl)

theorem already_waited (n : Nat) (r : Pending Value) :
    next ⟨List.replicate n .awaitOnly,r,true,true⟩ = .done r := by
  rw [← List.append_nil (List.replicate n Entry.awaitOnly),skip_nullish]
  rfl

theorem direct_throw (err : Value) :
    reply false (.error err) = .resumeNow err ∧
    reply true (.error err) = .awaitValue (.error err) := ⟨rfl,rfl⟩

theorem resumed (p : ObjectId) (c : Cursor) (v : Value) (h : State S) :
    continueWith p c (.ok v) true h = ({c with hasAwaited := true},h) := rfl

end JsProof.Objects.Resources
