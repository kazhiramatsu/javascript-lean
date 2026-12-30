import Test262StringThisFailureRead

/-! GetOwnPropertyNames filters out symbols. The returned dense array
is consumed once without mutation. A branch controls which diagnostic
expression is evaluated, never the method's observed completion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringThisFailure
open Objects
open Values (Text Number)
open StringScripts (World State proto getter)
open PrimitiveHome (key)

def onlyNames : List Key → List Text
  | [] => []
  | .string t :: ks => t :: onlyNames ks
  | .symbol _ :: ks => onlyNames ks

def keys := onlyNames prototype.ownKeys

theorem from_own {k : Text} (mem : k ∈ onlyNames ks) : Key.string k ∈ ks := by
  induction ks with
  | nil => cases mem
  | cons a ks ih =>
    cases a with
    | symbol => exact .tail _ (ih mem)
    | string =>
      cases mem with
      | head => exact .head _
      | tail _ more => exact .tail _ (ih more)

theorem each_once : keys.length = 52 ∧ (keys.map Key.string).Nodup ∧
    Assignments.ascii "constructor" ∈ keys := by
  refine ⟨rfl,unique rfl,?_⟩
  exact .tail _ (.head _)

def diagnostic (key : Text) (r : Receiver) :=
  Assignments.ascii "String.prototype." ++ key ++
    Assignments.ascii " called on incompatible " ++ r.spelling

def included (p : Program) (k : Text) :=
  p.failures.any fun x => decide (x = k)

def message (p : Program) (k : Text) (r : Receiver) :=
  if included p k then k else diagnostic k r

def expected (p : Program) (k : Text) : Objects.Completion Objects.Value :=
  if Key.string k = key "constructor" then .normal (.primitive (.text p.wanted))
  else .typeError

def fits (k : Text) :=
  Strings.allowed k && Strings.allowed (diagnostic k .null) &&
    Strings.allowed (diagnostic k .absent)

theorem messages : keys.all fits = true := rfl

theorem bounded (r : Receiver) (p : Program) (member : k ∈ keys) :
    Text.Representable (message p k r) := by
  have yes : fits k = true := by
    suffices ∀ ks : List Text, ks.all fits = true → k ∈ ks → fits k = true from
      this _ messages member
    intro ks
    induction ks with
    | nil => intro _ m; cases m
    | cons j ks ih =>
      intro all mem
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp all
      cases mem with
      | head => exact first
      | tail _ m => exact ih rest m
  obtain ⟨both,undef⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨plain,nullMsg⟩ := Bool.and_eq_true_iff.mp both
  apply Strings.allowed_iff.mp
  unfold message
  split
  · exact plain
  · cases r with
    | null => exact nullMsg
    | absent => exact undef

def Success (p : Program) (r : Receiver) (k : Text) :=
  Call r (.string k) (expected p k) ∧
  (Key.string k ≠ key "constructor" →
    (if included p k then p.listed else p.ordinary) = true ∧
    Text.Representable (message p k r))

inductive Walk (p : Program) (r : Receiver) : List Text → Prop
  | done : Walk p r []
  | more : Success p r k → Walk p r ks → Walk p r (k :: ks)

def symbolMessage (r : Receiver) :=
  Assignments.ascii "String.prototype[Symbol.iterator] called on incompatible " ++ r.spelling

def Verified (p : Program) :=
  ∀ r : Receiver, Strings.toText StringScripts.operations heap r.value =
    some (.normal r.spelling,heap) ∧
    (∀ order, List.Perm order keys → Walk p r order) ∧
    (Text.Representable (symbolMessage r) ∧ p.symbol = true ∧ Call r iterator .typeError)

def check (p : Program) :=
  decide (p.wanted = []) && p.listed && p.ordinary && p.symbol

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨yes,it⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨both,ordinary⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨want,listed⟩ := Bool.and_eq_true_iff.mp both
  have eq : p.wanted = [] := of_decide_eq_true want
  intro r
  refine ⟨interpolated r,?_,Strings.allowed_iff.mp (by cases r <;> rfl),it,symbol r⟩
  intro order perm
  suffices ∀ ks : List Text, (∀ k ∈ ks, k ∈ keys) → Walk p r ks from
    this _ fun _ mem => perm.mem_iff.mp mem
  intro ks
  induction ks with
  | nil => exact fun _ => .done
  | cons k ks ih =>
    intro sub
    have mem := sub k (.head _)
    refine .more ⟨?_,fun _ => ⟨?_,bounded r p mem⟩⟩ (ih fun _ m => sub _ (.tail _ m))
    · rw [expected,eq]
      exact called r (from_own mem)
    · split
      · exact listed
      · exact ordinary

end JsProof.Test262.StringThisFailure
