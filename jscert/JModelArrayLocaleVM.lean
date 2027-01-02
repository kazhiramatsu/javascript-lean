import JModelArrayMethods
import FlowLocaleSchedule
import FlowTypedJoinStringify
import ObjectArrayLocale

/-!
Reuse the same element scanner for ordinary locale conversion and
join. Locale supplies its separator up front. The forwarded argument
list is fixed before measuring length and retained by all later calls.
The separate stringify path performs dynamic join dispatch.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTextVM
open Objects Flow
open Values (Text)
open Objects.TypedArrays.Locale (Ops)
open Flow.Linear (machine Code)
open Flow.Effect (Implements)
variable {S A Q R : Type} {sys : System (Heap S) Q R}
  {m : LocaleSchedule.Methods S Q R} {ops : Ops S}
  {h t : Heap S} {v : Objects.Value} {sep : Text} {args : List Objects.Value}
  {budget : Nat} {out : Objects.Completion Text}

def join (o : ArrayJoin.Ops S) : JoinSchedule.Methods S Q R :=
  ⟨ArrayMethods.search o.base,fun v => ObjectEffect.lift fun h => o.text h v⟩

theorem join_ok (o : ArrayJoin.Ops S) : JoinSchedule.Models sys (join o) o :=
  ⟨ArrayMethods.search_ok o.base,fun _ => ObjectEffect.atomic _⟩

def stringify (o : ArrayJoin.Dispatch S) : JoinDispatch.Methods S Q R :=
  ⟨ArrayMethods.search o.base,fun fn self args => ObjectEffect.lift fun h =>
    o.call h fn self args⟩

theorem stringify_ok (o : ArrayJoin.Dispatch S) : JoinDispatch.Models sys (stringify o) o :=
  ⟨ArrayMethods.search_ok o.base,fun _ _ _ => ObjectEffect.atomic _⟩

def locale (o : Ops S) : LocaleSchedule.Methods S Q R :=
  ⟨ArrayMethods.search o.base,fun v args => ObjectEffect.lift fun h => o.invoke h v args,
    fun v => ObjectEffect.lift fun h => o.text h v⟩

theorem locale_ok (o : Ops S) : LocaleSchedule.Models sys (locale o) o :=
  ⟨ArrayMethods.search_ok o.base,fun _ _ => ObjectEffect.atomic _,fun _ => ObjectEffect.atomic _⟩

def capture (m : LocaleSchedule.Methods S Q R) (v : Objects.Value) (sep : Text)
    (args : List Objects.Value) : ObjectEffect.Code S Q R ArrayJoin.Plan :=
  ObjectEffect.next (IndexSearch.boxed m.base v) fun i =>
    Coercion.transform (JoinSchedule.measure (LocaleSchedule.adapt m args) i)
      (Outcome.map fun n => ⟨i,n,sep⟩)

theorem capture_iff (ok : LocaleSchedule.Models sys m ops) (v sep args) :
    Implements sys (capture m v sep args) (fun h => ArrayLocale.prepare ops h v sep args) :=
  ObjectEffect.chain (IndexSearch.boxed_iff ok.base v) fun i =>
    ObjectEffect.map (JoinSchedule.measure_iff (LocaleSchedule.adapted ok args) i)
      (Outcome.map fun n => (⟨i,n,sep⟩ : ArrayJoin.Plan))

def execute (m : LocaleSchedule.Methods S Q R) (v : Objects.Value) (sep : Text)
    (args : List Objects.Value) (budget : Nat) : ObjectEffect.Code S Q R Text :=
  ObjectEffect.next (capture m v sep args) fun p =>
    JoinSchedule.scan (LocaleSchedule.adapt m args) p 0 [] budget

theorem execute_iff (ok : LocaleSchedule.Models sys m ops) (v sep args budget) :
    Implements sys (execute m v sep args budget) (fun h => ArrayLocale.run ops h v sep args budget) :=
  ObjectEffect.chain (capture_iff ok v sep args) fun p =>
    JoinSchedule.scan_iff (LocaleSchedule.adapted ok args) p 0 [] budget

def Route (ops : Ops S) (h : Heap S) (v : Objects.Value) (sep : Text)
    (args : List Objects.Value) (budget : Nat) (out : Objects.Completion Text) (t : Heap S) :=
  VM.Trace Linear.expansion (VM.start (execute (locale ops) v sep args budget) h)
    (VM.start (.done out) t)

theorem executed : Route ops h v sep args budget out t ↔
    ArrayLocale.run ops h v sep args budget = some (out,t) :=
  Implements.trace (execute_iff (locale_ok ops) v sep args budget)

theorem route_iff : Route ops h v sep args budget out t ↔
    ∃ work, ArrayLocale.Ran ops h v sep args (out,t) work ∧ work ≤ budget :=
  executed.trans ArrayLocale.run_iff

end JsProof.JSCert.Registered.ArrayTextVM
