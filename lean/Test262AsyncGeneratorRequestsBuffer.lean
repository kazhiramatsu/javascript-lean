import Test262AsyncGeneratorRequestsSyntax

/-!
The generator queue and promise jobs are separate. Requests record fresh method-promise ids. Completing a request moves its head to the delivered prefix and attaches an iterator result. Closing the generator delivers an undefined done result to every remaining next request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
abbrev Record := Nat × Response

structure Buffer where
  issued : List Nat := []
  pending : List Nat := []
  delivered : List Record := []
  deriving Repr

def Buffer.Ordered (q : Buffer) : Prop := q.delivered.map Prod.fst ++ q.pending = q.issued

def Buffer.push (q : Buffer) (id : Nat) : Buffer :=
  {q with issued := q.issued ++ [id],pending := q.pending ++ [id]}

def Buffer.reply (q : Buffer) (id : Nat) (r : Response) (rest : List Nat) : Buffer :=
  {q with delivered := q.delivered ++ [(id,r)],pending := rest}

def ended : Response := .item Async.undef true

def Buffer.close (q : Buffer) : Buffer :=
  {q with delivered := q.delivered ++ q.pending.map (fun id => (id,ended)),pending := []}

def Buffer.find (q : Buffer) (id : Nat) : Option Response :=
  (q.delivered.find? (fun kv => kv.1 == id)).map Prod.snd

theorem Buffer.Ordered.initial : ({} : Buffer).Ordered := rfl

theorem Buffer.Ordered.push {q : Buffer} (ordered : q.Ordered) (id : Nat) :
    (q.push id).Ordered := by
  change q.delivered.map Prod.fst ++ (q.pending ++ [id]) = q.issued ++ [id]
  rw [← List.append_assoc,ordered]

theorem Buffer.Ordered.reply {q : Buffer} {id : Nat} {rest : List Nat} (ordered : q.Ordered)
    (next : q.pending = id :: rest) (r : Response) : (q.reply id r rest).Ordered := by
  change (q.delivered ++ [(id,r)]).map Prod.fst ++ rest = q.issued
  rw [List.map_append,List.append_assoc,← ordered,next]
  rfl

theorem Buffer.finished (xs : List Nat) :
    (xs.map (fun id => (id,ended))).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons id xs ih => rw [List.map_cons,List.map_cons,ih]

theorem Buffer.Ordered.close {q : Buffer} (ordered : q.Ordered) : q.close.Ordered := by
  change (q.delivered ++ q.pending.map (fun id => (id,ended))).map Prod.fst ++ [] = q.issued
  rw [List.append_nil,List.map_append,Buffer.finished]
  exact ordered

theorem Buffer.Ordered.drained {q : Buffer} (ordered : q.Ordered) (idle : q.pending = []) :
    q.delivered.map Prod.fst = q.issued := by
  rw [← ordered,idle,List.append_nil]

end JsProof.Test262.AsyncGeneratorRequests
