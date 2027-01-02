import JFlowApplication

/-!
Close a callee's parameters over an evaluated argument vector. Extra
values must already have been evaluated even when discarded. A shadowed
module binding cannot be compiled as a direct call.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Frames
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Certificate Integers Arguments

variable {m : Module} {fn : Flow.Decl} {s : World} {cs : Contracts} {i : Nat}
  {input : InputsByName} {keys : List String} {xs : List Int} {more : List Val}
  {name : String} {e : Flow.Expr}

def put (a : String) (x : Int) (rest : InputsByName) : InputsByName :=
  fun key => if key == a then x else rest key

def assign : List String → List Int → InputsByName
  | a::as, x::tail => put a x (assign as tail)
  | _, _ => fun _ => 0

theorem put_here (a : String) (x : Int) (f : InputsByName) : put a x f a = x := by
  have cmp : (a == a) = true := @decide_eq_true _ (String.decEq a a) rfl
  rw [put,cmp,ite_eq_left rfl]

theorem put_other (x : Int) (f : InputsByName) (fresh : name ∉ keys) :
    pack keys (put name x f) = pack keys f := by
  apply pack_eq
  intro key member
  have diff : key ≠ name := fun same => fresh (same ▸ member)
  have cmp : (key == name) = false := @decide_eq_false _ (String.decEq key name) diff
  rw [put,cmp]
  rfl

theorem packed (distinct : keys.Nodup) (enough : keys.length ≤ xs.length) :
    pack keys (assign keys xs) ++ (xs.drop keys.length).map big = xs.map big := by
  induction keys generalizing xs with
  | nil => rfl
  | cons a rest ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_succ_le_zero _ enough)
    | cons x tail =>
      obtain ⟨fresh,ok⟩ := List.nodup_cons.mp distinct
      change big (put a x (assign rest tail) a) ::
        (pack rest (put a x (assign rest tail)) ++ (tail.drop rest.length).map big) =
        big x :: tail.map big
      rw [put_here,put_other _ _ fresh,ih ok (Nat.le_of_succ_le_succ enough)]

theorem absent (distinct : name ∉ keys) :
    (Env.params keys (pack keys input ++ more)).find? (fun c => c.name == name) = none := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    change (Cell.mk key (.direct (big (input key))) true ::
      Env.params rest (pack rest input ++ more)).find? _ = _
    have diff : key ≠ name := fun same => distinct (List.mem_cons.mpr (.inl same.symm))
    have cmp : (key == name) = false := @decide_eq_false _ (String.decEq key name) diff
    rw [List.find?_cons]
    dsimp only
    rw [cmp]
    exact ih (fun member => distinct (.tail _ member))

structure Local (m : Module) (s : World) (keys : List String) (input : InputsByName) : Prop where
  read : ∀ key ∈ keys, Module.lookup m s key = some (big (input key))
  parent : ∀ key ∉ keys, ∀ id, Module.resolve m key = some id →
    Module.lookup m s key = some (.object id)

theorem entered (m : Module) (fn : Flow.Decl) (heap : Heap) (v : Val)
    (input : InputsByName) (more : List Val) :
    Local m (entry fn heap v (pack fn.params input ++ more)) fn.params input := by
  refine ⟨fun _ member => Arguments.lookup heap v member,?_⟩
  intro key free id found
  rw [Module.lookup,Module.reference]
  dsimp only [entry]
  rw [Env.find,absent free]
  dsimp only
  rw [found]
  rfl

/-- A destination needs an explicit proof of permission at the entry heap. -/
def Permitted (m : Module) (cs : Contracts) : Prop :=
  ∀ i fn, Module.functionAt m i = some fn → ∀ (s : World) (input : InputsByName) (extra : List Val),
    permit m cs (.invoke i .undef (pack fn.params input ++ extra)) s

structure Calculation (m : Module) (keys : List String) (e : Flow.Expr) where
  compute : InputsByName → Integers.Answer
  literal : Option {x : Int // ∀ f, compute f = .ok x} := none
  runs : ∀ {cs}, Permitted m cs → ∀ {s input}, Local m s keys input →
    Runs (guarded m cs) (eval m e) s (Exponent.result (compute input)) s

def leaf {t : ReadFormula.Term} (compiled : source id t = e)
    (bound : ∀ key ∈ names t, key ∈ keys) (legal : allowed t = true) : Calculation m keys e where
  compute input := Integers.value input t
  literal := match eq : Integers.literal t with
    | some x => some ⟨x,fun _ => static_value eq⟩
    | none => none
  runs := by
    intro cs _ s input frame
    cases compiled
    have ready : Ready m s t :=
      fun _ member => ⟨_,.int _,frame.read _ (bound _ member)⟩
    have reads : Reads (locals m s (names t)) input t :=
      fun _ member => stored member (frame.read _ (bound _ member))
    exact ((Environment.program t (installed ready)).exact _ _).mpr
      ⟨rfl,_,equality legal reads,rfl⟩

end JsProof.JSCert.FlowBridge.Frames
