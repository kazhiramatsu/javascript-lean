import Test262CompletionFlowLoop

/-!
For-in keys and for-of values are supplied by literal collections.
The arrays have an unmodified iterator chain with no return method.
IteratorClose therefore preserves the incoming abrupt completion and
records the operation. For-in and natural exhaustion omit the close.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

structure Entries where
  name : String
  array : Bool
  body : Action

def Entries.close (p : Entries) (s : State) : State :=
  if p.array then s.emit .close else s

def Entries.run (p : Entries) : List Scalar → Scalar → Action
  | [],v,s => some (returned v,s)
  | x :: xs,v,s => do
    let t ← s.write p.name x
    let (c,u) ← p.body (t.emit (.iterate x))
    if c.proceed [] then p.run xs (carry c v) u
    else pure (stop c v,p.close u)

inductive Enumerated (p : Entries) :
    List Scalar → Scalar → State → Completion → State → Prop
  | done : Enumerated p [] v s (returned v) s
  | resume : s.write p.name x = some t →
      p.body (t.emit (.iterate x)) = some (c,u) →
      c.proceed [] = true → Enumerated p xs (carry c v) u r last →
      Enumerated p (x :: xs) v s r last
  | abrupt : s.write p.name x = some t →
      p.body (t.emit (.iterate x)) = some (c,u) →
      c.proceed [] = false → Enumerated p (x :: xs) v s (stop c v) (p.close u)

variable {p : Entries} {s t u : State} {v x : Scalar} {xs : List Scalar}
  {c : Completion}

theorem Enumerated.replay (run : Enumerated p xs v s c t) :
    p.run xs v s = some (c,t) := by
  induction run with
  | done => rfl
  | resume put body more _ ih =>
    rw [Entries.run]
    refine repack put (repack body ?_)
    dsimp only
    rw [more]
    exact ih
  | abrupt put body exit =>
    rw [Entries.run]
    refine repack put (repack body ?_)
    dsimp only
    rw [exit]
    rfl

theorem entries_iff : p.run xs v s = some (c,t) ↔ Enumerated p xs v s c t := by
  refine ⟨?_,Enumerated.replay⟩
  intro ok
  induction xs generalizing s v with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [Entries.run] at ok
    obtain ⟨tmp,put,ok⟩ := unpack ok
    obtain ⟨⟨r,last⟩,body,ok⟩ := unpack ok
    dsimp only at ok
    cases exit : r.proceed [] with
    | false =>
      rw [exit] at ok
      cases ok
      exact .abrupt put body exit
    | true =>
      rw [exit] at ok
      exact .resume put body exit (ih ok)

theorem closes_array (array : p.array = true) (v : Scalar) (xs : List Scalar)
    (write : s.write p.name x = some t) (body : p.body (t.emit (.iterate x)) = some (c,u))
    (exit : c.proceed [] = false) :
    p.run (x :: xs) v s = some (stop c v,u.emit .close) := by
  have h := (Enumerated.abrupt (xs := xs) (v := v) write body exit).replay
  rw [Entries.close,array] at h
  exact h

theorem skips_close (keys : p.array = false) (v : Scalar) (xs : List Scalar)
    (write : s.write p.name x = some t) (body : p.body (t.emit (.iterate x)) = some (c,u))
    (exit : c.proceed [] = false) : p.run (x :: xs) v s = some (stop c v,u) := by
  have h := (Enumerated.abrupt (xs := xs) (v := v) write body exit).replay
  rw [Entries.close,keys] at h
  exact h

end JsProof.Test262.Completions.Flow
