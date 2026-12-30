import Test262IntlTaintedIndexRealm

/-!
Initialize the observable projection of the service. The options object
has null prototype. Every sequence of reads, including repetitions
and conditional skips, returns undefined without executing a hook.
Internal IDs retain the intermediate array and options after use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTaintedIndex
open Values Objects


open Intl (Service)
open Intl.BareTag (request built options und)
open IntlConstruction (ctor proto)
open ConstructorRealm (instanceObject)

def array (s : Service) := built request arrayProto (made s)
def last (s : Service) := options (array s)
def result (h : Heap Unit) : Option (Outcome Unit Objects.Value) :=
  some (.normal (.object freshId),h)

def load (s : Service) (keys : List Key) (h : Heap Unit) : Option (Outcome Unit Objects.Value) := do
  let (.normal _,t) ← Intl.Canonical.produce arrayProto [und] h | none
  let (.normal i,u) ← Intl.LocaleEntry.prepare (ArrayCallback.Dense.base poison) t .undef | none
  Intl.Options.inspect s poison i result keys u

def run (s : Service) (keys : List Key) :=
  Intl.invoke s ctor (some ctor) .undef [Intl.Locales.text und] (after s) fun target _ _ h => do
    let (.normal _,t) ← Intl.instanceAt (context s) (fun _ => proto) target h | none
    load s keys t

structure Initialized (s : Service) : Prop where
  binding : IntlConstruction.Selected s (after s)
  validated : Intl.Language.Necessary und ∧ Intl.Language.parts und = (und,[]) ∧
    Intl.Language.language und = true ∧ Intl.Canonical.normalized und = und
  prototype : (made s).node freshId = some (instanceObject proto)
  requestRead : Intl.BareTag.SingleRequest request arrayProto (made s)
  optionsMade : Intl.LocaleEntry.prepare (ArrayCallback.Dense.base poison) (array s) .undef =
    some (.normal (array s).nodes.length,last s)
  isolated : ∀ k, Get poison (last s) (array s).nodes.length k (.object (array s).nodes.length)
    2 (.normal .undef,last s)
  normally : ∀ keys, run s keys = result (last s)
  branded : ∀ old, Intl.initialized (Intl.register old freshId s) s.name (.object freshId) = true
  kept : (last s).node freshId = some (instanceObject proto) ∧
    (last s).node IntlConstruction.objectProto = some changed

theorem initialized {s : Service} (ok : targeted s = true) : Initialized s := by
  have absent : s ≠ .display := by intro h; rw [h] at ok; cases ok
  have req := Intl.BareTag.singleton request arrayProto (made s)
  refine ⟨selectedCtor s,Intl.BareTag.valid,rfl,req,Intl.BareTag.omitted _ _,
    Intl.BareTag.isolated _ _,?_,fun old => Intl.initialized_here old freshId s,⟨rfl,rfl⟩⟩
  intro ks
  rw [run,Intl.invoked,allocated]
  change load s ks (made s) = _
  have built := req.array.returned
  change Intl.Canonical.produce arrayProto [und] (made s) = some
    (.normal (.object (made s).nodes.length),array s) at built
  rw [load,built]
  exact Intl.BareTag.defaults absent poison (array s) result ks

def verify := matchesProgram

structure Passed (p : Program) : Prop where
  key : Key.string p.key = Assign.indexKey 1
  argument : p.tag = und
  supported : targeted p.which = true
  helper : Installed p.which
  call : Initialized p.which

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,matchesProgram,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2,installed _,initialized ok.2⟩
end JsProof.Test262.IntlTaintedIndex
