import Test262StringDefaultHintEffects

/-! A fresh activation shadows the outer variables. Restoring the
outer environment does not revert any heap updates. Closures contain
only literals. No accepted expressions read a free variable in a
called body or observe the function declarations as values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

def statementStep (h : World) : Command → Option World
  | .construct x s => construct h x s
  | .data x fs => record h x fs
  | .install x m s => install h x m s
  | .assert q d => do
    let (v,t) ← evaluate h q
    guard (Identity.same v (.primitive d))
    return t

inductive Step (h : World) : Command → World → Prop
  | construct : Constructed h x s t → Step h (.construct x s) t
  | data : Recorded h x fs t → Step h (.data x fs) t
  | install : Installed h x m s t → Step h (.install x m s) t
  | assert : Evaluated h q (.primitive d) t → Step h (.assert q d) t

theorem stepped (ok : statementStep h c = some t) : Step h c t := by
  cases c with
  | construct => exact .construct (constructed ok)
  | data => exact .data (recorded ok)
  | install => exact .install (installed ok)
  | assert q d =>
    obtain ⟨⟨v,u⟩,yes,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    cases eq : Identity.same v (.primitive d) with
    | false => rw [eq] at rest; cases rest
    | true =>
      rw [eq] at rest
      cases rest
      have val := (Identity.same_iff _ _).mp eq
      cases val
      exact .assert (evaluated yes)

def invoke (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do invoke (← statementStep h c) cs

inductive Body : World → List Command → World → Prop
  | done : Body h [] h
  | more : Step h c t → Body t cs u → Body h (c::cs) u

theorem invoked (ok : invoke h cs = some t) : Body h cs t := by
  induction cs generalizing h with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    obtain ⟨_,yes,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped yes) (ih more)

inductive Block where
  | global (c : Command)
  | localCall (name : String) (body : List Command)
  deriving Repr, Lean.ToExpr

def enter (h : World) := {h with extra.locals := []}
def leave (h t : World) := {t with extra.locals := h.extra.locals}

theorem restoration (h t : World) (name : String) :
    lookup (enter h) name = none ∧ lookup (leave h t) name = lookup h name ∧
    (leave h t).nodes = t.nodes ∧ (leave h t).extra.wrappers = t.extra.wrappers :=
  ⟨rfl,rfl,rfl,rfl⟩

def action (h : World) : Block → Option World
  | .global c => statementStep h c
  | .localCall _ cs => (invoke (enter h) cs).map (leave h)

inductive Action (h : World) : Block → World → Prop
  | global : Step h c t → Action h (.global c) t
  | called : Body (enter h) cs t → Action h (.localCall fn cs) (leave h t)

theorem performed (ok : action h b = some t) : Action h b t := by
  cases b with
  | global => exact .global (stepped ok)
  | localCall =>
    obtain ⟨_,yes,eq⟩ := Assign.map_some ok
    cases eq
    exact .called (invoked yes)

def run (h : World) : List Block → Option World
  | [] => some h
  | b::bs => do run (← action h b) bs

inductive Runs : World → List Block → World → Prop
  | done : Runs h [] h
  | more : Action h b t → Runs t bs u → Runs h (b::bs) u

theorem ran (ok : run h bs = some t) : Runs h bs t := by
  induction bs generalizing h with
  | nil => cases ok; exact .done
  | cons b bs ih =>
    obtain ⟨_,yes,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (performed yes) (ih more)

end JsProof.Test262.StringDefaultHint
