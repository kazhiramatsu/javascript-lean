import Test262StackAccessRealm
import Test262ErrorIdentityCases
import Test262GlobalConstructorProbe

/-!
The eight caught calls use ordinary primitive values, including Symbol and BigInt. The additional object argument is allocated before the rejected call. The constructor helper uses Reflect.construct with the candidate as newTarget. A separate new expression checks the target itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackAccess
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorIdentity (Target seed place isError Branded)
open JsProof.Objects.Iteration

inductive Mode where
  | get | getCtor | set | setCtor
  deriving Repr, Lean.ToExpr, DecidableEq

def Role.mode : Role → Mode
  | .get => .get
  | .set => .set
def Role.constructMode : Role → Mode
  | .get => .getCtor
  | .set => .setCtor

def roleTag : GeneratorMeta.Role := .builtIn

def Visible (r : Role) : Prop :=
  let a := Realm.local_
  Linked a start ∧ start.node (a.fn r) = some (a.body r) ∧ roleTag.callable = true

theorem visible (r : Role) : Visible r := by
  cases r <;> exact ⟨linked _,rfl,rfl⟩

def RejectedCtor (r : Role) (b : Bool) : Prop :=
  Visible r ∧ GlobalConstructor.helper roleTag.constructible = some b ∧
    (∀ build, Objects.Reflection.Construct.run (GlobalConstructor.enabled roleTag.constructible)
      GlobalConstructor.ops 0 build (GlobalConstructor.initial roleTag.constructible)
      (.object GlobalConstructor.target) (.object GlobalConstructor.arrayId)
      (some (.object GlobalConstructor.candidate)) =
      some (.typeError,GlobalConstructor.initial roleTag.constructible)) ∧
    ErrorIdentity.construct start roleTag = some (.typeError,start)

theorem constructor_iff : RejectedCtor r b ↔ b = false := by
  constructor
  · rintro ⟨_,answer,_⟩
    exact Option.some.inj (answer.symm.trans (GlobalConstructor.reflects _))
  · rintro rfl
    exact ⟨visible _,GlobalConstructor.reflects _,GlobalConstructor.invalid,rfl⟩

def receivers (s : Text) : List V :=
  [.undef,.primitive .null,.primitive (.flag true),.primitive (.flag false),
   .primitive (.number (.ofNat 1)),text s,.symbol 0,.primitive (.big 0)]

theorem primitives (s : Text) (hit : x ∈ receivers s) (i : ObjectId) : x ≠ .object i := by
  simp only [receivers,List.mem_cons,List.not_mem_nil] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|bad
  all_goals first | cases bad | intro e;cases e

def invoke (r : Role) (render : Render) (h : Store) (x : V) (s : Text) :=
  callbacks render (Realm.local_.fn r) x (if r = .set then [text s] else []) h

theorem invoke_bad (r : Role) (render : Render) (h : Store) (s value : Text)
    (hit : x ∈ receivers s) :
    invoke r render h x value = (.typeError,h) := by
  cases r with
  | get => exact get_primitive render h (primitives s hit)
  | set =>
    change (setStack unused h home x (text value)).getD _ = _
    rw [set_primitive _ _ (primitives s hit)]
    rfl

inductive Loop (r : Role) (render : Render) (h : Store) (v : Text) : List V → Nat → Prop where
  | done : Loop r render h v [] 0
  | step : invoke r render h x v = (.typeError,h) →
      Loop r render h v xs n → Loop r render h v (x::xs) (n+1)

theorem Loop.count (ok : Loop r render h v xs n) : n = xs.length := by
  induction ok with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem sweep (r : Role) (render : Render) (h : Store) (s v : Text) :
    Loop r render h v (receivers s) 8 := by
  have over (xs : List V) (subset : ∀ x ∈ xs, x ∈ receivers s) :
      Loop r render h v xs xs.length := by
    induction xs with
    | nil => exact .done
    | cons x xs ih =>
      exact .step (invoke_bad _ _ _ _ _ (subset x (.head _)))
        (ih (fun y hit => subset y (.tail _ hit)))
  exact over _ (fun _ hit => hit)

def Extra (h : Store) :=
  let a := place h false {prototype := some 0}
  setStack unused h home .undef (.primitive (.number .posZero)) = some (.typeError,h) ∧
    a.2.node a.1 = some {prototype := some 0} ∧
    setStack unused a.2 home (.primitive .null) (.object a.1) = some (.typeError,a.2)

theorem extra (h : Store) : Extra h := ⟨rfl,ErrorIdentity.place_node _ _ _,rfl⟩

def Protected (s t : Text) :=
  Visible .set ∧ setStack unused start home (.object home) (text s) = some (.typeError,start) ∧
    (∀ render, Set (callbacks render) start home key (text t) (.object home) 1 (.typeError,start)) ∧
    Realm.local_.prototype.own key = some (.accessor (some getter) (some setter) false true) ∧
    Visible .get ∧ Visible .set

theorem protected_home (s t : Text) : Protected s t :=
  ⟨visible _,refuses_home _ _ _ _,fun render => home_set _ render _,rfl,visible _,visible _⟩

inductive Program where
  | ctor (r : Role) (expected : Bool)
  | bad (r : Role) (tag s value : Text)
  | guardHome (s t getTag setTag : Text)
  deriving Repr, Lean.ToExpr

def approved (mode : Mode) : Program → Bool
  | .ctor r b => decide (mode = r.constructMode ∧ b = false)
  | .bad r tag _ _ => decide (mode = r.mode ∧ tag = ascii "function")
  | .guardHome _ _ g p => decide (mode = .set ∧ g = ascii "function" ∧ p = ascii "function")

def Observed (mode : Mode) : Program → Prop
  | .ctor r b => mode = r.constructMode ∧ RejectedCtor r b
  | .bad r tag s v => mode = r.mode ∧ tag = ascii "function" ∧ Visible r ∧
      (∀ render, Loop r render start v (receivers s) 8) ∧ (r = .set → Extra start)
  | .guardHome s t g p => mode = .set ∧ g = ascii "function" ∧ p = ascii "function" ∧ Protected s t

theorem approved_iff : approved mode p = true ↔ Observed mode p := by
  cases p with
  | ctor => simp only [approved,Observed,decide_eq_true_eq,constructor_iff]
  | bad =>
    rw [approved,Observed,decide_eq_true_eq]
    exact ⟨fun ⟨m,t⟩ => ⟨m,t,visible _,fun _ => sweep _ _ _ _ _,fun _ => extra _⟩,
      fun ⟨m,t,_⟩ => ⟨m,t⟩⟩
  | guardHome =>
    rw [approved,Observed,decide_eq_true_eq]
    exact ⟨fun ⟨m,g,t⟩ => ⟨m,g,t,protected_home _ _⟩,fun ⟨m,g,t,_⟩ => ⟨m,g,t⟩⟩

end JsProof.Test262.StackAccess
