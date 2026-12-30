import Test262IntlPluralMembersRealm

/-!
Evaluate each failure diagnostic, including ToPrimitive with its default hint, before invoking the callback. Framework calls use only ordinary data properties. The prototype's @@toStringTag affects concatenation without granting it a PluralRules slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralMembers
open Values Objects


open GeneratorMeta (V Store key ascii str num flag)
open IntlConstruction (calls proto)
open IntlSegmentString (dispatch primitive tags codec)
open IntlReceiverCalls (Visits visits)

def conversion : Conversion.Operations Unit where
  get h i k := Objects.get calls h i k (.object i) 3
  callable _ f := decide (f = .object 9 ∨ f = .object 13 ∨ f = .object 17)
  call h f self args :=
    match f,self,args with
    | .object 9,.object _,[] => Tagging.run tags h self
    | .object 13,.object _,[] => some (.normal self,h)
    | .object 17,.object i,[] => ArrayJoin.stringify (dispatch primitive) h (.object i)
    | _,_,_ => none

def process (h : Store) (v : V) : Option Text := do
  let (.normal primitive,t) ← Conversion.Exotic.run conversion Symbols.Constant.toPrimitive.id h none v | none
  guard (decide (t = h))
  let .normal text ← codec.asText primitive | none
  return text

def Message (h : Store) (v : V) (s : Text) :=
  ∃ primitive, Conversion.Exotic.Converts conversion Symbols.Constant.toPrimitive.id h none v
    (.normal primitive,h) ∧ codec.asText primitive = some (.normal s)

theorem processed {h v s} (ok : process h v = some s) : Message h v s := by
  unfold process at ok
  obtain ⟨⟨result,t⟩,convert,rest⟩ := GeneratorMeta.unpack ok
  cases result with
  | typeError | throwValue => cases rest
  | normal p =>
    obtain ⟨_,same,nextStep⟩ := GeneratorMeta.unpack rest
    have eq : t = h := of_decide_eq_true (GeneratorMeta.guarded same)
    subst t
    have stop : (do
      let .normal text ← codec.asText p | none
      return text) = some s := nextStep
    cases raw : codec.asText p with
    | none => rw [raw] at stop; cases stop
    | some r =>
      rw [raw] at stop
      cases r <;> cases stop
      exact ⟨_,Conversion.Exotic.run_iff.mp convert,raw⟩

def blank : Intl.Slots := fun _ _ => false
def bad (x : V) :=
  (process frame x).isSome && !(Intl.initialized blank "PluralRules" x)

def Invalid (x : V) :=
  (∃ t, Message frame x t) ∧ Intl.Rejects blank "PluralRules" x [] frame

theorem invalid {x} (ok : bad x = true) : Invalid x := by
  rw [bad,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨?_,Intl.reject ok.2⟩
  cases result : process frame x with
  | none => rw [result] at ok; cases ok.1
  | some t => exact ⟨t,processed result⟩

def outer (name : V) :=
  (decide (name = str "select") || decide (name = str "resolvedOptions")) && targets.all bad

structure Borrowed : Prop where
  members : ∀ m, Stored m
  source : IntlConstruction.Selected .plural frame
  distinct : Method.select.id ≠ Method.resolved.id
  table : frame.node 14 = some functions
  targetList : frame.node 15 = some (ArrayCallback.Dense.buffer (some 16) targets)
  names : ∀ (factory : Arrays.Factory Unit) (call : Calls Unit) (box : Assign.Boxing Unit),
    ∃ out j, Enumerate.Enumerates (Enumerate.ordinary factory call box) frame .names (.object 14) out ∧
      out.result = .normal j ∧ Enumerate.Created factory frame (fields.map Enumerate.spelling) j out.heap
  order : Visits (fields.map Enumerate.spelling) outer
  rows : ∀ m, Stored m ∧ Visits targets bad ∧ ∀ x ∈ targets, Invalid x
  localWalk : ∀ (call : Calls Unit) fn, ArrayCallback.Executes (ArrayCallback.Dense.ops call fn bad)
    frame (ArrayCallback.Dense.request 15 fn)
    ⟨.normal .undef,frame,ArrayCallback.Dense.events 15 fn 0 targets⟩
  cases : fields.length * targets.length = 14

theorem borrowed : Borrowed := by
  have good : Intl.ResultTable.Good fields := Intl.ResultTable.admitted (by kernel_rfl)
  have ok : targets.all bad = true := by kernel_rfl
  refine ⟨stored,live,by decide,rfl,rfl,?_,?_,?_,?_,rfl⟩
  · intro factory call box
    exact good.names (fill:=payload) rfl factory call box
  · apply visits (by decide)
    change ((true && targets.all bad) && ((true && targets.all bad) && true)) = true
    rw [ok];rfl
  · exact fun m => ⟨stored m,visits (by decide) ok,fun x member => invalid ((checked_all _ _).mp ok x member)⟩
  · exact fun call fn => ArrayCallback.Dense.executes call fn (proto:=some 16) rfl (by decide) ok

def Prototype := Stored .select ∧ Intl.Rejects blank "PluralRules" (.object proto) [num 0] frame

theorem prototype : Prototype := ⟨stored _,Intl.reject rfl⟩

def Allocated := Instance ∧
  Tagging.Describes tags allocated (.object proto) (.normal (str "[object Intl.PluralRules]"),allocated) ∧
  Message allocated (.object proto) (ascii "[object Intl.PluralRules]")

theorem allocatedOK : Allocated :=
  ⟨instanceReady,Tagging.sound (by kernel_rfl),processed (by kernel_rfl)⟩
end JsProof.Test262.IntlPluralMembers
