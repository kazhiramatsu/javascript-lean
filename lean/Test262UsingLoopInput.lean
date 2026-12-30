import Test262UsingAccessInput
import ObjectGlobalVarWrite

/-!
Ordinary one-iteration declarations and a synchronous generator yielding one object. Keep the three observation cells distinct. The lexical disposable binding and the loop control variable are not aliases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingLoop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket)
open UsingOrder (hint)


inductive Case where
  | classic (during after : Bool)
  | iterator (before during after : Bool)
  deriving Lean.ToExpr, Repr

structure Program where
  async : Bool
  method : Family
  checks : Case
  deriving Lean.ToExpr, Repr

def inside := "wasDisposedInForStatement"
def beforeYield := "wasDisposedBeforeIteration"
def duringBody := "wasDisposedBeforeBody"
def resumed := "wasDisposedAfterIteration"
def disposed : ResourceEffect.Source := .read "resource" [key "disposed"]

def init (name : String) (v : V) : ResourceEffect.Op := .variableDef name (.init (.literal v))

def compare (x : String) (b : Bool) : ResourceEffect.Op :=
  .same (.read x []) (.constant (flag b))

def Program.subject (p : Program) : UsingAccess.Subject :=
  .single p.method (decide (p.method = .async)) (.write false)

def Program.preparation (p : Program) : List ResourceEffect.Op :=
  .variableDef "resource" (.init (.fresh p.subject.member)) ::
  match p.checks with
  | .classic .. => [init "i" (num 0),init inside .undef]
  | .iterator .. =>
    [init duringBody (flag false),init beforeYield (flag false),init resumed (flag false)]

def Program.observations (p : Program) : List ResourceEffect.Op :=
  match p.checks with
  | .classic x y => [compare inside x,.same disposed (.constant (flag y))]
  | .iterator x y z => [compare beforeYield x,compare duringBody y,compare resumed z]

def initial (name : String) : V := if name = inside then .undef else flag false

def snapshot (name : String) (f : Frame) : Option Frame := do
  let value ← ResourceEffect.source f.env f.heap disposed
  let h ← GlobalVar.write f.env.scope f.heap (key name) (initial name) value
  return {f with heap:=h}

def Recorded (name : String) (f g : Frame) : Prop :=
  ∃ value, ResourceEffect.source f.env f.heap disposed = some value ∧ g.env = f.env ∧
    ∀ strict, GlobalVar.Assigned f.env.scope (ResourceStack.calls f.env.family)
      strict f.heap (key name) (initial name) value g.heap

theorem recorded {name f g} (ok : snapshot name f = some g) : Recorded name f g := by
  obtain ⟨value,seen,rest⟩ := unpack ok
  obtain ⟨h,write,last⟩ := unpack rest
  cases last
  exact ⟨value,seen,rfl,GlobalVar.assigned _ write⟩

def install (p : Program) (f : Frame) (i : ObjectId) : Option (Ticket × Frame) := do
  guard (f.env.family = hint p.async)
  let (ticket,t) ← UsingRun.capture (ResourceEffect.hooks f.env) f.env.family i f.heap
  guard (ticket.wrapped = (p.async && decide (p.method = .sync)))
  return (ticket,{f with heap:=t})

def Installed (p : Program) (f : Frame) (i : ObjectId) (ticket : Ticket) (g : Frame) : Prop :=
  f.env.family = hint p.async ∧ ticket.receiver = i ∧ g.env = f.env ∧
  ticket.wrapped = (p.async && decide (p.method = .sync)) ∧
  UsingRun.Captured (ResourceEffect.hooks f.env) f.env.family i f.heap ticket g.heap

theorem installed {p f i ticket g} (ok : install p f i = some (ticket,g)) :
    Installed p f i ticket g := by
  obtain ⟨_,kind,rest⟩ := unpack ok
  obtain ⟨⟨item,t⟩,found,rest⟩ := unpack rest
  obtain ⟨_,wrapped,last⟩ := unpack rest
  cases last
  have cap := UsingRun.captured found
  exact ⟨gate.mp kind,cap.selection.1,rfl,gate.mp wrapped,cap⟩

/-- Assignment is the last expression in the body. The update value in
    a classical for-loop is ignored. DisposeResources preserves the value
    of that assignment on the normal path. -/
def release (ticket : Ticket) (name : String) (f : Frame) : Option Frame := do
  let value ← ResourceEffect.lookup f.env f.heap name
  let result ← UsingRun.dispose f.env f.env.family [ticket] (.ok value) f.heap
  let .ok v := result.1 | none
  guard (v = value)
  return {f with heap:=result.2}

def Released (ticket : Ticket) (name : String) (f u : Frame) : Prop :=
  ∃ value, ResourceEffect.lookup f.env f.heap name = some value ∧ u.env = f.env ∧
    UsingRun.Disposed f.env f.env.family [ticket] (.ok value) f.heap [ticket.call] (.ok value,u.heap)

theorem released {ticket name f u} (ok : release ticket name f = some u) :
    Released ticket name f u := by
  obtain ⟨value,got,rest⟩ := unpack ok
  obtain ⟨⟨r,h⟩,ran,rest⟩ := unpack rest
  cases r with
  | error => cases rest
  | ok v =>
    obtain ⟨_,same,last⟩ := unpack rest
    cases (show v = value from gate.mp same)
    cases last
    exact ⟨_,got,rfl,UsingRun.disposed ran⟩

end JsProof.Test262.UsingLoop
