import ObjectPrototypeStable

/-! An assertion sequence is verified for every ordinary heap that
contains the initial immutable-prototype root. Fresh argument objects
are retained, and every pre-existing heap node is preserved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeImmutable
open Objects
open Objects.Prototypes (encode)
open Objects.Prototypes.Change (API Applied applied immutable_result)
variable {S : Type}

inductive Proposal where
  | nilLink | root | array | ordinary | created | literal
  deriving Repr, Lean.ToExpr

def evaluate (root array : ObjectId) (h : Heap S) : Proposal → Option ObjectId × Heap S
  | .nilLink => (none,h)
  | .root => (some root,h)
  | .array => (some array,h)
  | .ordinary => (some h.nodes.length,(h.allocate {prototype := some root}).2)
  | .created | .literal => (some h.nodes.length,(h.allocate {}).2)

def Keeps (h t : Heap S) :=
  ∀ i o, h.node i = some o → t.node i = some o

theorem preserved (root array : ObjectId) (h : Heap S) (p : Proposal) :
    Keeps h (evaluate root array h p).2 := by
  intro i o hit
  cases p with
  | nilLink | root | array => exact hit
  | ordinary => exact Heap.allocate_preserves hit {prototype := some root}
  | created | literal => exact Heap.allocate_preserves hit {}

inductive Expect where
  | receiver | truth (b : Bool) | fail | undef
  deriving Repr, Lean.ToExpr, DecidableEq

def Expect.answer (root : ObjectId) : Expect → Objects.Completion Objects.Value
  | .receiver => .normal (.object root)
  | .truth b => .normal (.primitive (.flag b))
  | .fail => .typeError
  | .undef => .normal .undef

def expected (api : API) (p : Proposal) : Expect :=
  match api,p with
  | .object,.nilLink => .receiver
  | .reflect,.nilLink => .truth true
  | .legacy,.nilLink => .undef
  | .reflect,_ => .truth false
  | _,_ => .fail

theorem predicted {root array : ObjectId} {h : Heap S} {o : Object}
    (found : h.node root = some o) (proto : o.prototype = none) (api : API) (p : Proposal) :
    let (link,t) := evaluate root array h p
    Applied root api t (.object root) (encode link) ((expected api p).answer root,t) := by
  have eq := immutable_result (preserved root array h p root o found) (evaluate root array h p).1 api
  rw [proto] at eq
  cases p <;> cases api <;> exact applied eq

inductive Instruction where
  | update (api : API) (p : Proposal) (want : Expect)
  | extensible
  deriving Repr, Lean.ToExpr

abbrev Program := List Instruction

def test : Instruction → Bool
  | .update api p answer => decide (expected api p = answer)
  | .extensible => true

inductive Step (root array : ObjectId) : Heap S → Instruction → Heap S → Prop where
  | observe : h.node root = some o → o.extensible = true → Step root array h .extensible h
  | update : evaluate root array h p = (link,t) →
      Applied root api t (.object root) (encode link) (want.answer root,t) →
      Step root array h (.update api p want) t

inductive Steps (root array : ObjectId) : Heap S → Program → Heap S → Prop where
  | nil : Steps root array h [] h
  | cons : Step root array h cmd t → Steps root array t cmds u →
      Steps root array h (cmd::cmds) u

theorem step {root array : ObjectId} {h : Heap S} {o : Object}
    (found : h.node root = some o) (proto : o.prototype = none) (ext : o.extensible = true)
    {cmd} (ok : test cmd = true) : ∃ t, Step root array h cmd t ∧ Keeps h t := by
  cases cmd with
  | extensible => exact ⟨h,.observe found ext,fun _ _ seen => seen⟩
  | update api p answer =>
    have agree : expected api p = answer := of_decide_eq_true ok
    subst answer
    exact ⟨_,.update rfl (predicted found proto api p),preserved root array h p⟩

def check (p : Program) := p.all test

def Verified (p : Program) :=
  ∀ {T : Type} (h : Heap T) (root array : ObjectId) (o : Object),
    h.node root = some o → o.prototype = none → o.extensible = true →
      ∃ t, Steps root array h p t ∧ Keeps h t

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact fun h _ _ _ _ _ _ => ⟨h,.nil,fun _ _ seen => seen⟩
  | cons cmd cmds ih =>
    intro T h root array o found proto ext
    unfold check at ok
    rw [List.all_cons] at ok
    obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,one,frame⟩ := step (array := array) found proto ext now
    obtain ⟨u,more,after⟩ := ih rest t root array o (frame _ _ found) proto ext
    exact ⟨u,.cons one more,fun i v seen => after i v (frame i v seen)⟩

end JsProof.Test262.PrototypeImmutable
