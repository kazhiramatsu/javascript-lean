import ObjectIntlGetterFrame

/-!
The first exceptional Get aborts initialization before its continuation.
This is a partial semantics for primitive "en" or omitted locales. Locale
data and formatting are unobservable with the admitted prior options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
def locale (omitted : Bool) :=
  if omitted then Value.undef else Value.primitive (.text (ascii "en"))
def valid (s : Service) (omitted : Bool) := !(omitted && decide (s = .locale))

variable {S A : Type}

def attempt (s : Service) (omitted : Bool) (x : Getter) (h : Heap S)
    (after : Heap S → Option (Outcome S A)) : Option (Outcome S A) :=
  let args := [locale omitted,Value.object h.nodes.length]
  Intl.invoke s 5 (some 5) .undef args (x.ready h) fun newTarget _ _ t => do
    let out ← get (x.calls h) t newTarget (field "prototype") (.object newTarget) 1
    out.bind fun p u => do
      guard (p = .object 6)
      guard (valid s omitted)
      inspect s (x.calls h) h.nodes.length after (keys s) (u.allocate serviceObject).2

structure Asserted (s : Service) (omitted : Bool) (x : Getter) (h : Heap S) : Prop where
  newName : (x.before 0).own x.name = none
  own : (x.entered h).node h.nodes.length = some (x.bag 0 (Getter.methodId h))
  allocated : (x.entered h).node (Getter.methodId h) = some Getter.getter
  thrown : Raises s (x.calls h) h.nodes.length x.name (.object (x.reason h))
    (x.finish h) (keys s) (x.entered h)
  callback : x.calls h (Getter.methodId h) (.object h.nodes.length) [] (x.entered h) =
    (.throwValue (.object (x.reason h)),x.finish h)
  errorPrototype : ∀ call, Get call (x.entered h) x.errorCtor (field "prototype")
    (.object x.errorCtor) 1 (.normal (.object x.errorProto),x.entered h)
  fresh : (x.entered h).node (x.reason h) = none
  identifies : ∀ call, Get call (x.finish h) (x.reason h) (field "constructor")
    (.object (x.reason h)) 2 (.normal (.object x.errorCtor),x.finish h)
  abrupt : ∀ (A : Type) (after : Heap S → Option (Outcome S A)),
    attempt s omitted x h after = some (.throwValue (.object (x.reason h)),x.finish h)

variable {s : Service} {omitted : Bool} {h : Heap S} {x : Getter}

theorem assert_getter (f : Frame h) (admitted : valid s omitted = true)
    (fresh : x.newEntry = true) (seen : x.reached s (keys s) = true) :
    Asserted s omitted x h := by
  have thrown := Getter.checked f seen
  refine ⟨Getter.fresh fresh 0,x.named h,x.callable h,thrown,x.invoke h,x.prototype f,
    Heap.allocate_fresh _ x.problem,x.identifies f,?_⟩
  intro B after
  have lookup : Get (x.calls h) (x.ready h) 5 (field "prototype") (.object 5) 1
      (.normal (.object 6),x.ready h) :=
    ⟨some ⟨5,.data (.object 6) false false false⟩,
      .own ((f.alloc _).alloc _).origin rfl,.data⟩
  unfold attempt
  rw [Intl.invoked,get_iff.mp lookup]
  change (do
    guard (valid s omitted)
    inspect s (x.calls h) h.nodes.length after (keys s) (x.entered h)) = _
  rw [admitted]
  exact thrown.exact after

end JsProof.Objects.Intl.Options
