import Test262IntlModeAbruptState

/-!
Run normal allocation and locale preparation before selecting the
requested option in order. An abrupt ToString cannot fall through to
the list of permitted spelling checks or allocate a RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlModeAbrupt
open Values Objects


open GeneratorMeta (Store V)
open IntlConstruction (ctor proto calls ops)
open IntlInvalidOptions.Scene (en lists strings)
open Objects.Intl.Options (ascii)
open Objects.Intl.Locales (text)

def finish (box : Assign.Ops Unit) : Intl.Resolve.Continue Unit V :=
  fun _ _ v h => do
    let ⟨.normal k,t,_⟩ ← (Intl.Options.Site.mk .number false).prepare box h v | none
    Intl.Options.select .number calls k mode.key (Intl.Constraint.finish conversion mode.rule 11)
      mode.schedule t

def run (x : V) (box : Assign.Ops Unit) :=
  Intl.Resolve.construct .number (ops (base x)) (fun _ => proto) ctor lists en
    (.object 17) (base x) (finish box)

structure Failure (x : V) (result : Outcome Unit V) : Prop where
  selected : IntlConstruction.Selected .number (base x)
  prepared : ∀ box, (Intl.Options.Site.mk .number false).prepare box (stage x)
    (.object 17) = some ⟨.normal 17,stage x,[]⟩
  prior : Intl.Options.ReadTo .number calls (stage x) 17 mode.key x mode.schedule
  conversion : Intl.Constraint.finish conversion mode.rule 11 x (stage x) = some result
  outcome : ∀ box, run x box = some result

theorem named (x : V) : IntlConstruction.Selected .number (base x) :=
  ⟨IntlConstruction.registered _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem entered (x : V) (go : Intl.Resolve.Continue Unit V) :
    Intl.Resolve.construct .number (ops (base x)) (fun _ => proto) ctor lists en
      (.object 17) (base x) go = go 18 [ascii "en"] (.object 17) (stage x) := by
  have selected := named x
  have fresh : Intl.instanceAt (ops (base x)) (fun _ => proto) ctor (base x) =
      some (.normal 18,created x) := by
    have got : Get (ops (base x)).calls (base x) ctor ConstructorRealm.protoKey
        (.object ctor) (ops (base x)).fuel (.normal (.object proto),base x) := selected.prototype
    rw [Intl.instanceAt,ConstructorRealm.own_object got]
    rfl
  have lang : Intl.Canonical.collectInput lists (created x) en =
      some (.normal [ascii "en"],stage x) :=
    Intl.Canonical.one (tag:=ascii "en") calls strings rfl
  rw [Intl.Resolve.allocated fresh,Intl.Resolve.start,lang];rfl

theorem prepared (box : Assign.Ops Unit) (h : Store) (i : ObjectId) (tags : List Text) :
    finish box i tags (.object 17) h =
      Intl.Options.select .number calls 17 mode.key (Intl.Constraint.finish conversion mode.rule 11)
        mode.schedule h := rfl

theorem failed {x : V} {result : Outcome Unit V}
    (error : Intl.Constraint.finish conversion mode.rule 11 x (stage x) = some result) : Failure x result := by
  have selected := named x
  have early : (stage x).node 0 = some {} := rfl
  have data : (stage x).node 17 = some (mode.option.literalBag x) := rfl
  have got : Intl.Options.ReadTo .number calls (stage x) 17 mode.key x mode.schedule :=
    (Intl.Options.literal_data mode.option x).read data early (Intl.Constraint.reached mode) calls
  refine ⟨selected,fun _ => rfl,got,error,?_⟩
  intro box
  rw [run,entered,prepared,got.select_eq]
  exact error

theorem typeError (i : SymbolId) : Failure (.symbol i) (.typeError,stage (.symbol i)) :=
  failed rfl

theorem customError : Failure broken (cause (stage broken)) := failed rfl

end JsProof.Test262.IntlModeAbrupt
