import Test262TemporalWrongFailure

/-!
The asserted exception is computed from the actual value of arg.
Only the primitive string alternative satisfies typeof arg === "string".
The constructor and prototype operands come from genuine intrinsic
lookups rather than from fresh user objects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {g : ObjectId} {v : V} {dynamic : Bool}

inductive Sample where
  | scalar (d : Datum)
  | symbol | empty | constructorOf (f : Family) | prototypeOf (f : Family)
  deriving Lean.ToExpr

def expected (dynamic : Bool) : V → Fault
  | .primitive (.text _) => if dynamic then .range else .type
  | _ => .type

def accepts (route : Route) (dynamic : Bool) : Sample → Bool
  | .scalar (.text x) => dynamic && badString route.target x
  | .scalar d => !Like.passes route (.primitive d)
  | .symbol | .empty => true
  | .constructorOf f | .prototypeOf f => decide (owner route.target = f)

inductive Make (r : Realm) (w : World S) : Sample → V → World S → Prop where
  | scalar {d} : Make r w (.scalar d) (.primitive d) w
  | symbol : Make r w .symbol (.symbol w.symbol) {w with symbol := w.symbol+1}
  | empty {i : ObjectId} {z : World S} : TemporalTypes.Made r w [] i z → Make r w .empty (.object i) z
  | constructorOf {f a} : TemporalBuiltin.ValueSlot w.heap r.root f.name a →
      r.calls a = true → Make r w (.constructorOf f) (.object a) w
  | prototypeOf {f a} : TemporalBuiltin.ValueSlot w.heap r.root f.name a →
      TemporalBuiltin.PrototypeSlot w.heap a (r.prototype f) →
      Make r w (.prototypeOf f) (.object (r.prototype f)) w

def Stable (route : Route) (dynamic : Bool) (w : World S) (x : V) :=
  ∀ z, w.extendsHeap z → ∀ opt, Overflow z opt →
    Failure z route opt x (expected dynamic x)

theorem Stable.later (h : Stable route dynamic w v) (ext : w.extendsHeap z) :
    Stable route dynamic z v :=
  fun _ e => h _ (World.append ext e)

theorem scalar (w : World S) {d}
    (ok : accepts route dynamic (.scalar d) = true) :
    Stable route dynamic w (.primitive d) := by
  intro z _ opt _
  cases d with
  | text x =>
    rw [accepts,Bool.and_eq_true] at ok
    rw [expected,ok.1]
    exact stringError z opt ok.2
  | undef =>
    apply Failure.primitive
    exact (Like.rejected_iff _ _ _).mpr (Bool.not_eq_true' _ |>.mp ok)
  | null | number | flag | big => exact .primitive (fun _ _ => rfl)

theorem make {a} (lib : Library w r route.target i g)
    (ok : accepts route dynamic a = true) :
    ∃ x z, Make r w a x z ∧ Stable route dynamic z x ∧ w.extendsHeap z := by
  cases a with
  | scalar d => exact ⟨_,_,.scalar,scalar w ok,World.unchanged _⟩
  | symbol =>
    refine ⟨_,_,.symbol,(fun _ _ _ _ => .primitive (fun _ _ => rfl)),?_⟩
    exact ⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩
  | empty =>
    obtain ⟨j,z,init,h,ext⟩ := TemporalTypes.made r w []
    have emptyObj := empty h (lib.clean.preserved ext)
    exact ⟨_,_,.empty init,fun _ e _ ready => blankError route ready (emptyObj.later e),ext⟩
  | constructorOf f =>
    have eq : owner route.target = f := of_decide_eq_true ok
    subst f
    exact ⟨_,_,.constructorOf lib.binding lib.callable.1,
      fun _ e _ ready => blankError route ready (lib.function.later e),World.unchanged _⟩
  | prototypeOf f =>
    have eq : owner route.target = f := of_decide_eq_true ok
    subst f
    exact ⟨_,_,.prototypeOf lib.binding lib.path,
      fun _ e _ _ => .brand rfl (throws (lib.prototype.later e)),World.unchanged _⟩

end JsProof.Test262.TemporalWrong
