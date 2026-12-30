import ObjectRegExpDynamicSyntax
import Test262RegExpLineTable

/-! For a sequence of assert.throws(SyntaxError, () => eval(...))
forms, the closed expression creates a fresh thunk and an error for
each member. The host predicate is explicit. Every previously
allocated node survives the two allocations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpDynamicChecks
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpIterator (globalId functionPrototype)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName)
open JsProof.Test262.RegExpLine (initial evalName intrinsic)
open RegExpLineTable (thunk error constructor)
open RegExpDynamicSyntax (evaluate Raised evaluate_iff)
open BoxedBrand (link)
variable {h t : World} {allow bad : Text → Bool} {reason : Text → Prop} {s : Text}

def Extends (h : World) := ∀ i o, initial.node i = some o → h.node i = some o

def next (h : World) := error (thunk h)

theorem keep (known : Extends h) : Extends (next h).2 :=
  fun i o old => Heap.allocate_preserves (Heap.allocate_preserves (known i o old) _) _

theorem eval_ref (known : Extends h) : evalName.Read (thunk h) := by
  have root := known globalId ((initial.node globalId).getD {}) rfl
  have saved := Heap.allocate_preserves root (proto functionPrototype)
  exact ⟨_,.own saved (d := link intrinsic) rfl,.data⟩

theorem returned (known : Extends h) : (constructor (next h).1).Read (next h).2 := by
  have fresh := (thunk h).node_allocate (RegExpFault.fault syntaxPrototype)
  have inherited := keep known syntaxPrototype ((initial.node syntaxPrototype).getD {}) rfl
  exact ⟨_,.parent fresh rfl rfl (.own inherited (d := link syntaxCtor) rfl),.data⟩

structure Expected (reason : Text → Prop) (h : World) (s : Text) : Prop where
  global : syntaxName.Read h
  fresh : h.node h.nodes.length = none ∧
    (thunk h).node h.nodes.length = some (proto functionPrototype)
  intrinsic : evalName.Read (thunk h)
  valid : Text.Representable s
  cause : reason s
  throws : ∀ allow : Text → Bool, allow s = true →
    Raised allow reason s syntaxPrototype (thunk h) (next h).1 (next h).2
  caught : (constructor (next h).1).Read (next h).2

def checks (bad : Text → Bool) (s : Text) := Strings.allowed s && bad s

theorem expected (law : ∀ x, bad x = true ↔ reason x) (known : Extends h)
    (ok : checks bad s = true) : Expected reason h s := by
  obtain ⟨valid,invalid⟩ := Bool.and_eq_true_iff.mp ok
  have root := known globalId ((initial.node globalId).getD {}) rfl
  have why := (law s).mp invalid
  let f := proto functionPrototype
  exact ⟨⟨_,.own root (d := link syntaxCtor) rfl,.data⟩,
    ⟨h.allocate_fresh f,h.node_allocate f⟩,eval_ref known,Strings.allowed_iff.mp valid,why,
    fun _ yes => RegExpDynamicSyntax.raises yes why _ _,returned known⟩

inductive Ran (reason : Text → Prop) : World → List Text → World → Prop
  | done {h : World} : Ran reason h [] h
  | nextEntry {h t : World} {s : Text} : Expected reason h s → Ran reason (next h).2 rest t → Ran reason h (s::rest) t

theorem sequence (law : ∀ x, bad x = true ↔ reason x) (known : Extends h)
    (ok : xs.all (checks bad) = true) : ∃ t, Ran reason h xs t ∧ Extends t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.done,known⟩
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,ran,kept⟩ := ih (keep known) rest
    exact ⟨t,.nextEntry (expected law known first) ran,kept⟩

theorem Ran.each (ok : Ran reason h xs t) (mem : s ∈ xs) : ∃ u, Expected reason u s := by
  induction ok with
  | done => cases mem
  | nextEntry head _ ih =>
    cases mem with
    | head => exact ⟨_,head⟩
    | tail _ rest => exact ih rest

theorem Ran.growth (ok : Ran reason h xs t) : t.nodes.length = h.nodes.length + 2*xs.length := by
  induction ok with
  | done => rfl
  | nextEntry _ _ ih =>
    have size (v : World) : (next v).2.nodes.length = v.nodes.length + 2 := by
      simp only [next,error,thunk,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
    rw [ih,size,List.length_cons,Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm]

end JsProof.Test262.RegExpDynamicChecks
