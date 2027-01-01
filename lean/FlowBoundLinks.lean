import FlowBindProfile
import FlowObjectAccept
import FlowSeries
import Test262BoundMetadata

/-! Each link obtains its method before applying the shared bind plan.
A borrowed method reads Function.prototype even if the target has lost
that property. Only a normal completion can enter the next link. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundLinks
open BoundMetadata
open DescriptorScripts (Store)
open Flow.Forward.Profile (Call Code Sys Match)
open Flow.Observation (exit record)
open Flow.Callback.Algorithm (pure)
open Objects (Outcome)

abbrev Script (A : Type) := Flow.Plan Store Call Flow.Reply A

def expansion : Flow.Expansion Store Call Flow.Reply :=
  Flow.Forward.Profile.expand fun h i self xs => some (calls i self xs h)

def machine := Flow.plain expansion

def lookup (q : Link) (i : Nat) : Script (Objects.Completion Flow.Val) :=
  .action (fun h => Objects.get calls h (q.owner i) bindKey (.object (q.owner i)) h.nodes.length)
    "missing bind lookup"

def link (q : Link) (i : Nat) : Code DescriptorScripts.State Nat :=
  (lookup q i).bind fun
  | .normal (.object f) =>
    if f == intrinsic then Flow.Binding.create (Flow.Binding.Profile.ops calls) i q.count
    else .blocked "unexpected bind function"
  | _ => .blocked "expected inherited bind function"

def chain : List Link → Nat → Code DescriptorScripts.State Nat
  | [], i => pure i
  | q::more, i => Flow.Callback.Algorithm.bind (link q i) (chain more)

def request (r : Request) : Code DescriptorScripts.State Nat :=
  .read fun h =>
    match resolve h r.name with
    | some i => chain r.chain i
    | none => .blocked "unknown function binding"

variable {sys : Sys DescriptorScripts.State} {h t : Store} {i : Nat} {q : Link} {qs : List Link}
  {r : Request} {out : Objects.Completion Nat}

theorem looked :
    Flow.Corresponds sys h (lookup q i)
      (Objects.get calls h (q.owner i) bindKey (.object (q.owner i)) h.nodes.length) id := by
  apply Flow.Corresponds.exact_iff.mpr
  intro c t
  rw [lookup,Flow.Runs.action_iff]
  cases Objects.get calls h (q.owner i) bindKey (.object (q.owner i)) h.nodes.length <;> rfl

theorem link_matches : Match sys h (link q i) (applyLink q h i) := by
  unfold link applyLink
  apply Flow.Corresponds.bind looked
  rintro ⟨tag,u⟩ _
  cases tag with
  | normal v =>
    cases v with
    | object f =>
      dsimp only [id]
      cases on : f == intrinsic with
      | false => exact Flow.Corresponds.blocked _
      | true => exact Flow.Binding.Profile.create
    | _ => exact Flow.Corresponds.blocked _
  | _ => exact Flow.Corresponds.blocked _

theorem chain_matches : Match sys h (chain qs i) (follow qs i h) := by
  induction qs generalizing i h with
  | nil => exact Flow.Corresponds.pure rfl
  | cons q qs ih =>
    rw [chain,follow]
    exact link_matches.bind fun _ _ => ih

theorem matches_request : Match sys h (request r) (issue h r) := by
  rw [request,issue]
  apply Flow.Corresponds.read
  cases resolve h r.name with
  | none => exact Flow.Corresponds.blocked _
  | some => exact chain_matches

theorem link_iff :
    Flow.Runs sys (link q i) h (exit id out) t ↔ Applied q h i (out,t) :=
  link_matches.iff.trans applied_iff

theorem request_iff :
    Flow.Runs sys (request r) h (exit id out) t ↔ Issued h r (out,t) :=
  matches_request.iff.trans issue_iff

theorem unavailable {e : Flow.Exit Nat} (missing : issue h r = none) :
    ¬ Flow.Runs sys (request r) h e t :=
  Match.unsupported matches_request missing e

end JsProof.Test262.BoundLinks
