import Test262DynamicThisRead
import Test262ModuleImportSpaceJobs

/-!
The request preserves the original receiver as well as the converted specifier. Import promise 1 resumes the async function owning promise 2. Then invokes one of the two $DONE callbacks. Catch receives a fulfillment and forwards it to promise 4. Even a failing assertion must not be mistaken for success merely because the Script's returned promise fulfills.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicThis
open Values
open DynamicArgument (Claim Namespace)
open ModuleImportSpace (Engine Protocol result namespaceValue)
open ModuleDynamic (returned assertionFailed)

structure Request where
  receiver : Objects.Value
  path : Text
  attributes : List (Text × Text)
  promise : Nat
  deriving Repr

def issue (strict : Bool) (text : Text) : Option Request := do
  let (v,h) ← invoke strict text
  let path ← specifier h v
  pure ⟨v,path,[],1⟩

def sent (strict : Bool) (text : Text) : Request :=
  ⟨(enter strict realm text).1,text,[],1⟩

theorem issued (strict : Bool) (path : Text) :
    issue strict path = some (sent strict path) := by cases strict <;> rfl

theorem equivalent (path : Text) :
    let a := sent false path
    let b := sent true path
    issue false path = some a ∧ issue true path = some b ∧
    a.receiver ≠ b.receiver ∧ a.path = b.path ∧ a.attributes = b.attributes :=
  ⟨issued _ _,issued _ _,Ne.symm (distinct path),rfl,rfl⟩

def inspect (p : Program) (m : Namespace) : Bool :=
  Claim.agrees m p.first && Claim.agrees m p.second

theorem observations {p : Program} {m : Namespace} (h : inspect p m = true) :
    m.read p.first.key = some (.value (.scalar p.first.expected)) ∧
    m.read p.second.key = some (.value (.scalar p.second.expected)) := by
  rw [inspect,Bool.and_eq_true] at h
  exact ⟨Claim.observed h.1,Claim.observed h.2⟩

def notification : Async.Outcome → List (List Async.Value)
  | .fulfilled v | .rejected v => [[v]]

structure Reply where
  out : ModuleImportSpace.Report
  notices : List (List Async.Value)
  script : Async.Value
  deriving Repr

def drive (fn : String) (passed : Bool) : Option Reply := do
  let out ← ModuleImportSpace.settled (.awaiting fn) passed
  pure ⟨out,notification out.notice,.promise 4⟩

structure Lifecycle (fn : String) (passed : Bool) (r : Reply) : Prop where
  settled : ModuleImportSpace.settled (.awaiting fn) passed = some r.out
  before : ∃ s : Engine, ModuleImportSpace.beginJobs .resume = some s ∧
    s.queue = [(.publish,returned)] ∧ s.lookup 1 = some (.pending [.resume]) ∧
    s.lookup 2 = some (.pending [.notify]) ∧ s.lookup 3 = some (.pending [.forward]) ∧
    s.lookup 4 = some (.pending [])
  resumed : ∃ s : Engine, ModuleImportSpace.reach .resume = some s ∧
    s.queue = [] ∧ s.lookup 1 = some (.settled namespaceValue) ∧
    s.lookup 2 = some (.pending [.notify]) ∧ ModuleImportSpace.report s passed = some r.out
  certificate : Protocol passed r.out
  notices : r.notices = [[if passed then .scalar .undef else .testError 0]]
  thenResult : r.out.state.lookup 3 = some (.settled returned)
  last : r.script = .promise 4

theorem lifecycle (fn : String) (passed : Bool) :
    ∃ r, drive fn passed = some r ∧ Lifecycle fn passed r := by
  cases passed <;> exact ⟨_,rfl,rfl,⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨_,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem mismatch {p m} (h : inspect p m = false) :
    ∃ r, drive p.fn (inspect p m) = some r ∧
    r.out.state.lookup 2 = some (.settled assertionFailed) ∧
    r.notices = [[.testError 0]] ∧ r.out.state.lookup 4 = some (.settled returned) ∧
    r.out.state.unhandled = [] := by
  rw [h]
  obtain ⟨r,step,t⟩ := lifecycle p.fn false
  exact ⟨r,step,t.certificate.callback,t.notices,t.certificate.finalValue,t.certificate.quiet⟩

end JsProof.Test262.DynamicThis
