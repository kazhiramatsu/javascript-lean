import Test262ProxyWithState

/-!
Three disjoint outcomes matter here. Normal and abrupt completions
both retain the current state. An unsupported reduction cannot pass an
exception assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Signal (α : Type) where
  | normal (value : α)
  | abrupt (fault : Fault)
  deriving Repr

structure Eval (α : Type) where
  run : World → Option (Signal α × World)

variable {α β : Type}

def Eval.chain (act : Eval α) (next : α → Eval β) : Eval β where
  run s := do
    let (result,t) ← act.run s
    match result with
    | .normal x => (next x).run t
    | .abrupt e => return (.abrupt e,t)

instance : Monad Eval where
  pure x := ⟨fun s => some (.normal x,s)⟩
  bind := Eval.chain

def unsupported : Eval α := ⟨fun _ => none⟩
def throwFault (e : Fault) : Eval α := ⟨fun s => some (.abrupt e,s)⟩
def readWorld : Eval World := ⟨fun s => some (.normal s,s)⟩
def writeWorld (t : World) : Eval Unit := ⟨fun _ => some (.normal (),t)⟩

def need (b : Bool) : Eval Unit :=
  if b then pure () else unsupported

def event (e : Event) : Eval Unit := ⟨fun s => some (.normal (),s.emit e)⟩

def demand (v : Option α) : Eval α :=
  match v with
  | some a => pure a
  | none => unsupported

def inspectWorld (f : World → Option α) : Eval α := ⟨fun s => do return (.normal (← f s),s)⟩

def alter (f : World → Option World) : Eval Unit :=
  ⟨fun s => do return (.normal (),← f s)⟩

def action (f : World → Option (α × World)) : Eval α :=
  ⟨fun s => do
    let (v,t) ← f s
    return (.normal v,t)⟩

def catches (k : Kind) (perform : Eval Unit) : Eval Unit where
  run s := do
    let (.abrupt why,t) ← perform.run s | none
    guard (decide (why.kind = k))
    return (.normal (),t.emit (.caught why))

theorem chain_normal {f : Eval α} {g : α → Eval β} {s t v}
    (first : f.run s = some (.normal v,t)) :
    (f >>= g).run s = (g v).run t := by
  change (Eval.chain f g).run s = _
  rw [Eval.chain]
  dsimp only
  rw [first]; rfl

theorem chain_abrupt {f : Eval α} {g : α → Eval β} {s t why}
    (first : f.run s = some (.abrupt why,t)) :
    (f >>= g).run s = some (.abrupt why,t) :=
  repack first rfl

theorem chain_unsupported {f : Eval α} {g : α → Eval β} {s}
    (first : f.run s = none) : (f >>= g).run s = none := by
  change (Eval.chain f g).run s = _
  rw [Eval.chain]
  dsimp only
  rw [first]; rfl

theorem catches_iff {k perform s t} :
    (catches k perform).run s = some (.normal (),t) ↔
      ∃ why u, perform.run s = some (.abrupt why,u) ∧ why.kind = k ∧ t = u.emit (.caught why) := by
  constructor
  · intro done
    obtain ⟨⟨sig,u⟩,hit,done⟩ := unpack done
    cases sig with
    | normal => cases done
    | abrupt reason =>
      obtain ⟨_,checked,done⟩ := unpack done
      cases done; exact ⟨_,_,hit,of_decide_eq_true (guarded checked),rfl⟩
  · rintro ⟨why,u,hit,rfl,rfl⟩
    refine repack hit ?_
    dsimp only
    rw [decide_eq_true rfl]; rfl
end JsProof.Test262.ProxyWith
