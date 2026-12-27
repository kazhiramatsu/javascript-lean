import Test262ClassScheduleReplay

/-!
Two independent failures. A throw while capturing a computed key stops
all later keys. A throw during instance initialization keeps the effects
of earlier field initializers, with no construction of later fields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)
open ClassDefinition (capture fill stage)

def Raised.items (r : Raised) : List Item :=
  [⟨false,.value (str "x"),.step r.increment⟩,
   ⟨false,.value (str "y"),.raise⟩,⟨false,.value (str "z"),.step r.increment⟩]

def Raised.initial (r : Raised) := put SuperErrors.initial "x" (num r.start)

def Raised.run (r : Raised) : Option World := do
  let (cls,h) ← blank r.initial "C"
  let (ps,w) ← captureFields h r.items
  let t ← applyFields true cls.ctor w ps
  let (self,u) ← ClassDefault.base .empty t [] cls.ctor
  let (.throwValue err,z) ← stage false init self u ps | none
  guard (SuperErrors.byConstructor z err "Test262Error")
  guard (decide (ObjectBox.lookup z "x" = some (num r.expected)))
  return z

def Raised.Passed (r : Raised) (z : World) :=
  ∃ cls h ps w t self u err, blank r.initial "C" = some (cls,h) ∧
    Captured plain eval h r.items ps w ∧ Filled init cls.ctor w (selected true ps) t ∧
    ClassDefault.Built .empty t [] cls.ctor self u ∧
    Interrupted init self err u (selected false ps) z ∧
    SuperErrors.byConstructor z err "Test262Error" = true ∧
    ObjectBox.lookup z "x" = some (num r.expected)

theorem raised_iff {r : Raised} {z : World} : r.run = some z ↔ r.Passed z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,cls,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,names,ok⟩ := unpack ok
    obtain ⟨_,stat,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,failed,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,caught,ok⟩ := unpack ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,_,_,cls,capture_iff.mp names,applied_iff.mp stat,
      ClassDefault.built_iff.mp made,ClassDefinition.interrupted_iff.mp failed,guarded caught,
      of_decide_eq_true (guarded seen)⟩
  · rintro ⟨_,_,_,_,_,_,_,_,cls,names,stat,made,failed,caught,seen⟩
    unfold Raised.run
    refine repack cls (repack (capture_iff.mpr names) (repack (applied_iff.mpr stat) ?_))
    refine repack (ClassDefault.built_iff.mpr made) (repack (ClassDefinition.interrupted_iff.mpr failed) ?_)
    exact repack (by rw [caught];rfl) (repack (by rw [decide_eq_true seen];rfl) rfl)

def Raised.saved (r : Raised) : List Saved :=
  [⟨false,key "x",.step r.increment⟩,⟨false,key "y",.raise⟩,
   ⟨false,key "z",.step r.increment⟩]

theorem Raised.keys (r : Raised) (h : World) :
    capture plain eval h r.items = some (.normal r.saved,h) := rfl

theorem Raised.before_throw {r : Raised} {z : World} (ok : r.Passed z) :
    ∃ cls h self u changed updated defined err,
      blank r.initial "C" = some (cls,h) ∧ ClassDefault.Built .empty h [] cls.ctor self u ∧
      Objects.Compound.Executes (counter r.increment) (.binary .add) u (.normal updated,changed) ∧
      Defined changed self (key "x") (.fresh .undef) defined ∧
      SuperErrors.fresh defined SuperErrors.testCtor = some (err,z) ∧
      SuperErrors.byConstructor z err "Test262Error" = true ∧
      ObjectBox.lookup z "x" = some (num r.expected) := by
  obtain ⟨cls,h,ps,w,t,self,u,err,built,stored,stat,made,failed,observed,seen⟩ := ok
  have equality := Option.some.inj ((r.keys h).symm.trans (ClassDefinition.captured_iff.mpr stored))
  cases equality
  change Filled init cls.ctor h [] t at stat
  cases stat
  change Interrupted init self err u
    [⟨false,key "x",.step r.increment⟩,⟨false,key "y",.raise⟩,
     ⟨false,key "z",.step r.increment⟩] z at failed
  cases failed with
  | here bad =>
    obtain ⟨⟨tag,_⟩,_,result⟩ := unpack bad
    cases tag <;> cases result
  | later first defined rest =>
    obtain ⟨identity,_,updated⟩ := step_iff.mp first
    cases identity
    cases rest with
    | here raised => exact ⟨_,_,_,_,_,_,_,_,built,made,updated,defined,raise_iff.mp raised,observed,seen⟩
    | later bad _ _ =>
      obtain ⟨⟨_,_⟩,_,done⟩ := unpack bad
      cases done

def NameError.first (a : NameError) : Item := ⟨a.staticKey,.raise,.value .undef⟩
def NameError.next (a : NameError) : Item := ⟨false,.setFlag a.write,.value .undef⟩

def NameError.run (a : NameError) (h : World) : Option World := do
  let (_,t) ← blank h "C"
  let (.throwValue err,w) ← capture plain eval t [a.first,a.next] | none
  guard (SuperErrors.byConstructor w err "Test262Error")
  guard (decide (ObjectBox.lookup w "neverExecuted" = some (flag a.observed)))
  return w

def NameError.Passed (a : NameError) (h w : World) :=
  ∃ cls t err, blank h "C" = some (cls,t) ∧
    SuperErrors.fresh t SuperErrors.testCtor = some (err,w) ∧
    (∀ rest, capture plain eval t (a.first::rest) = some (.throwValue err,w)) ∧
    SuperErrors.byConstructor w err "Test262Error" = true ∧
    ObjectBox.lookup w "neverExecuted" = some (flag a.observed)

theorem first_failed {a : NameError} {h w : World} {err : V}
    (ok : capture plain eval h [a.first,a.next] = some (.throwValue err,w)) :
    SuperErrors.fresh h SuperErrors.testCtor = some (err,w) := by
  have names := ClassDefinition.capture_iff.mp ok
  rw [ClassDefinition.Names] at names
  cases names with
  | thrown failed => exact raise_iff.mp failed
  | normal never _ =>
    obtain ⟨⟨_,_⟩,_,bad⟩ := unpack never
    cases bad

theorem name_error_iff {a : NameError} {h w : World} : a.run h = some w ↔ a.Passed h w := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,cls,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,failed,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,caught,ok⟩ := unpack ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    have raised := first_failed failed
    exact ⟨_,_,_,cls,raised,fun rest => ClassDefinition.key_exception (raise_iff.mpr raised),
      guarded caught,of_decide_eq_true (guarded seen)⟩
  · rintro ⟨_,_,_,cls,_,failed,caught,seen⟩
    unfold NameError.run
    refine repack cls (repack (failed [a.next]) ?_)
    exact repack (by rw [caught];rfl) (repack (by rw [decide_eq_true seen];rfl) rfl)
end JsProof.Test262.ClassSchedule
