import FlowPromiseIdentitySelect
import FlowSeries
import Test262PromiseIdentityContext
import Test262PromiseIdentityCustom

/-! Context tests retain their writes. A custom then is invoked directly
on the original receiver. Each script callback has its own effect, and
two calls to the same callback remain two distinct events. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseIdentityComposition
open PromiseIdentity
open Objects (ObjectId Key)
open PromiseLift (Val Heap target native builtin thenKey ctorKey initialArg otherArg log)
open PromiseLiftComposition (access access_eq)
open Flow.Linear
open Flow.Linear.Query (eval)
open PromiseLift (watch)

def context (a : Trial) : Code Heap Unit :=
  (assign ctorKey a.assign.value).bind fun _ => (start a.context.value).bind fun
    | ⟨_,.typeError,none⟩ => .done ()
    | _ => .blocked "missed primitive TypeError"

theorem context_eq (a : Trial) (h : Heap) : store (context a) h = trial h a := by
  rw [context,store_then,assign_eq,trial]
  cases replace h ctorKey a.assign.value with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_bind,start_eq]
    rcases resolve t a.context.value with _|⟨_,r,job⟩
    · rfl
    cases r <;> cases job <;> rfl

theorem contexts_eq (code : List Trial) (h : Heap) :
    store (Flow.Series.compile context code) h = contexts h code := by
  induction code generalizing h with
  | nil => rfl
  | cons a xs ih =>
    rw [Flow.Series.compile,store_then,context_eq,contexts]
    cases trial h a with
    | none => rfl
    | some u => exact ih u

def act (op : Channel) : Code (Local × Heap) Unit :=
  .read fun s => .write (s.1,log s.2 op.event) <| .read fun t =>
    .write (t.1.act op,t.2) (.done ())

theorem custom_eq (body : List Channel) (s : Local) (h : Heap) :
    store (Flow.Series.compile act body) (s,h) = some (custom s h body) := by
  induction body generalizing s h with
  | nil => rfl
  | cons op xs ih =>
    rw [Flow.Series.compile,store_then]
    exact ih (s.act op) (log h op.event)

theorem custom_append (xs ys : List Channel) (s : Local) (h : Heap) :
    custom s h (xs ++ ys) =
      let mid := custom s h xs
      custom mid.1 mid.2 ys := by
  induction xs generalizing s h with
  | nil => rfl
  | cons op xs ih => exact ih (s.act op) (log h op.event)

def member (id : ObjectId) : Code Heap Unit :=
  (access id thenKey (.object id)).bind fun
    | .normal (.object fn) =>
      insist (fn == watch) <| .read fun u =>
        .write (log u (.invoke fn (.object id) [.object initialArg,.object otherArg])) (.done ())
    | _ => .blocked "expected custom then"

def call : Code Heap Unit :=
  (assign thenKey (.object watch)).bind fun _ => (start owner).bind fun
    | ⟨_,.normal (.object id),none⟩ => member id
    | _ => .blocked "expected promise identity"

def direct (body : List Channel) : Query.Op (Local × Heap) :=
  (isolate (initial false) call).bind fun first =>
    (isolate ({},first.2) (Flow.Series.compile act body)).bind fun out => .done out.2

theorem call_eq : store call (initial false) = some beforeCall := by
  rw [call,store_then,assign_eq,(write_then ..).2]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_bind,start_eq,unchanged]
  dsimp only [Option.map,Option.bind_eq_bind,Option.bind,paired,source]
  rw [member,store_bind,access_eq]
  rfl

theorem direct_eq (body : List Channel) : eval (direct body) = called body := by
  rw [direct,Query.bind,Query.run,store_effect,call_eq]
  dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
  rw [Query.bind,Query.run,store_effect,custom_eq,direct_call]; rfl

end JsProof.Test262.PromiseIdentityComposition
