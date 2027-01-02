import JModelProxyRoute

/-! Route once. Only a normal endpoint may enter the underlying
operation. Its outcome retains the exact final heap of that operation,
including the heap reached when user code throws. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransit
open Objects (Heap ObjectId Outcome Key Descriptor)
open Objects.Proxies (Direct Trapped)
open Objects.Proxies.Forward (Endpoint Links Lookup Enabled Reaches Dispatched)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
variable {S A B : Type} {h u t : Heap S} {i : ObjectId} {fuel : Nat}
variable {links : Links S} {lookup : Lookup S} {m : Select S}

abbrev Base (S A : Type) := ObjectId → Code S A
abbrev Trap (S A : Type) := ObjectId → ObjectId → ObjectId → Code S A

def Directly (p : Base S A) (plain : Direct S A) :=
  ∀ j, Implements machine (p j) (fun h => plain h j)

def Traps (q : Trap S A) (active : Trapped S A) :=
  ∀ f owner target, Implements machine (q f owner target) (fun h => active h f owner target)

def enter (p : Base S A) (q : Trap S A) : Endpoint → Code S A
  | .ordinary j => p j
  | .trap f owner target => q f owner target

def through (links : Links S) (m : Select S) (p : Base S A) (q : Trap S A)
    (n : Nat) (i : ObjectId) : Code S A :=
  next (route links m n i) (enter p q)

variable {p : Base S A} {q : Trap S A} {plain : Direct S A} {active : Trapped S A}
    {out : Objects.Completion A}

theorem enter_iff (base : Directly p plain) (trap : Traps q active) (e) :
    Implements machine (enter p q e) (Objects.Proxies.Forward.invoke plain active e) := by
  cases e with
  | ordinary j => exact base j
  | trap f owner target => exact trap f owner target

theorem through_iff (ok : Selects m lookup) (base : Directly p plain) (trap : Traps q active)
    (links : Links S) (n i) :
    Implements machine (through links m p q n i)
      (fun h => Objects.Proxies.Forward.through links lookup plain active n h i) :=
  chain (route_iff ok links n i) (enter_iff base trap)

theorem dispatched (ok : Selects m lookup) (base : Directly p plain) (trap : Traps q active) :
    Runs machine (through links m p q fuel i) h out t ↔
      Dispatched links lookup plain active fuel h i (out,t) :=
  (through_iff ok base trap links fuel i).trans Objects.Proxies.Forward.through_iff

theorem normal {v : A} :
    Runs machine (through links m p q fuel i) h (.normal v) t ↔
      ∃ ep u, Runs machine (route links m fuel i) h (.normal ep) u ∧
        Runs machine (enter p q ep) u (.normal v) t := by
  rw [through,next,Runs.bind_iff]
  constructor
  · rintro ⟨reply,u,arrived,finish⟩
    cases reply with
    | normal ep => exact ⟨_,_,arrived,finish⟩
    | _ => cases finish
  · rintro ⟨ep,u,arrived,finish⟩
    exact ⟨_,_,arrived,finish⟩

theorem deeper (ok : Selects m lookup)
    (done : Runs machine (through links m p q fuel i) h out t) (n : Nat) :
    Runs machine (through links m p q (fuel+n) i) h out t := by
  obtain ⟨a,u,arrived,finish⟩ := Runs.bind_iff.mp done
  exact Runs.bind_iff.mpr ⟨_,_,sufficient ok arrived n,finish⟩

theorem changed_target {j handler}
    (live : links h i = .live j handler)
    (skip : Runs machine (m handler) h (.normal none) u) :
    Runs machine (through links m p q (fuel+1) i) h out t ↔
      Runs machine (through links m p q fuel j) u out t := by
  rw [runs_iff,through,next,sequence,route,effect,live]
  dsimp only [next]
  rw [sequence,runs_iff.mp skip,runs_iff,through,next,sequence]
  rfl

theorem chosen {j handler fn}
    (live : links h i = .live j handler)
    (pick : Runs machine (m handler) h (.normal (some fn)) u) :
    Runs machine (through links m p q (fuel+1) i) h out t ↔
      Runs machine (q fn handler j) u out t := by
  rw [runs_iff,through,next,sequence,route,effect,live]
  dsimp only [next]
  rw [sequence,runs_iff.mp pick,runs_iff]
  rfl

theorem thrown {j handler err}
    (live : links h i = .live j handler)
    (bad : Runs machine (m handler) h (.throwValue err) u) :
    Runs machine (through links m p q (fuel+1) i) h out t ↔
      out = .throwValue err ∧ t = u := by
  rw [runs_iff,through,next,sequence,route,effect,live]
  dsimp only [next]
  rw [sequence,runs_iff.mp bad]
  change some (Objects.Completion.throwValue err,u) = some (out,t) ↔ _
  rw [Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun a => ⟨a.1.symm,a.2.symm⟩,fun a => ⟨a.1.symm,a.2.symm⟩⟩

end JsProof.JSCert.Registered.ProxyTransit
