import Test262DateSecondMethod

/-!
Each declaration installs a new object and a fresh toString closure
in one shared heap. Looking up an argument recovers both identities.
Repeated references leave the same identities in the environment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldLog
open Objects Objects.Dates
open Values (Text)
open DateFieldRealm (Ready Handle add added)

abbrev State := World Text

structure Binding where
  name : String
  message : Text
  result : Nat
  deriving Repr, Lean.ToExpr

structure Entry where
  code : Binding
  receiver : ObjectId
  function : ObjectId

abbrev Env := List Entry

def install : List Binding → State → Env × State
  | [],w => ([],w)
  | b::bs,w =>
    let i := w.heap.nodes.length
    let (env,t) := install bs (add w)
    (⟨b,i,i+1⟩::env,t)

def resolve (x : String) : Env → Option Entry
  | [] => none
  | h::t => if h.code.name = x then some h else resolve x t

def Live (env : Env) (w : State) : Prop :=
  Ready w ∧ ∀ x a, resolve x env = some a → Handle w a.receiver a.function

variable {w t : State}

theorem installed (pre : Ready w) (bs : List Binding) :
    let result := install bs w
    w.extendsHeap result.2 ∧ Live result.1 result.2 := by
  induction bs generalizing w with
  | nil => exact ⟨World.refl _,pre,fun _ _ hit => by cases hit⟩
  | cons b bs ih =>
    obtain ⟨first,arg⟩ := added pre
    obtain ⟨rest,ok,old⟩ := ih (pre.keep first)
    refine ⟨World.append first rest,ok,?_⟩
    intro x a hit
    change resolve x (⟨b,w.heap.nodes.length,w.heap.nodes.length+1⟩::
      (install bs (add w)).1) = some a at hit
    rw [resolve] at hit
    split at hit
    · cases hit;exact arg.keep rest
    · exact old x a hit

def log (w : State) (s : Text) := {w with heap := {w.heap with extra := s}}

theorem live_log {env} (pre : Live env w) (s : Text) : Live env (log w s) := by
  obtain ⟨⟨active,root,utc,call⟩,pre⟩ := pre
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := active
  refine ⟨⟨⟨a,b,c,d,e,f,g,h,i⟩,root,utc,call⟩,?_⟩
  intro x entry hit
  obtain ⟨obj,fn,diff,slot⟩ := pre x entry hit
  exact ⟨obj,fn,diff,slot⟩

end JsProof.Test262.DateFieldLog
