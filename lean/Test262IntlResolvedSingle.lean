import Test262IntlResolvedSyntax
import Test262IntlResolvedRealm
import Test262IntlResolvedProbe

/-!
Bind the actual constructor values first. Resolve the resulting
slots for every host locale, then execute the whole helper sequence
on that fresh ordinary object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResolved
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options.Record (Bag Results string collect display write ordinary Initialized initialized
  resolve independent resolved result)

def Computed.value (kind member : V) : Computed → V
  | .string v => Intl.Options.Record.string v
  | .kind => kind
  | .member => member

def Case.options (c : Case) (kind member : V) : Bag :=
  match c.fields with
  | .combo none => [("type",kind)]
  | .combo (some name) => [(name,member),("type",kind)]
  | .explicit k none => [("type",string k)]
  | .explicit k (some v) => [("type",string k),("languageDisplay",string v)]

def Case.expected (c : Case) (kind member : V) : Requests :=
  c.probes.map fun req => (req.key,req.expected.value kind member)

def check (options : Bag) (tests : Requests) :=
  match collect .display options with
  | none => false
  | some slots =>
    match display slots with
    | none => false
    | some fields => valid (write ordinary fields) tests

def single (c : Case) (k v : V) :=
  check (c.options k v) (c.expected k v)

def start : Classes.Store := ⟨made.2.nodes,{}⟩
def store (xs : Results) (i : ObjectId) := if i = made.1 then some xs else none
def active := Intl.register (fun _ _ => false) made.1 .display

structure Complete (opts : Bag) (tests : Requests) : Prop where
  actual : Receiver
  execute : ∃ slots fields, Initialized .display opts slots ∧ display slots = some fields ∧
    ∀ locale, ∃ id h t,
      resolve active (store slots) (.object made.1) locale start = some (.normal id,h) ∧
      start.node id = none ∧ h.node id = some (result locale fields) ∧
      (result locale fields).prototype = some 0 ∧ Tested id h tests t

theorem checked {opts tests} (ok : check opts tests = true) : Complete opts tests := by
  unfold check at ok
  split at ok
  next => cases ok
  next slots gathered =>
    split at ok
    next => cases ok
    next fields filled =>
      refine ⟨receiver,slots,fields,initialized gathered,filled,?_⟩
      intro locale
      have slot : store slots made.1 = some slots := by rw [store,ite_eq_left rfl]
      have ready : active made.1 Intl.Service.display.name = true :=
        Intl.initialized_here (fun _ _ => false) made.1 .display
      obtain ⟨run,fresh,node,parent⟩ := resolved start locale ready slot filled
      obtain ⟨last,trace⟩ := verifiedProbes node (independent locale fields) ok
      exact ⟨_,_,last,run,fresh,node,parent,trace⟩

def Success (c : Case) (kind member : V) :=
  Complete (c.options kind member) (c.expected kind member)

end JsProof.Test262.IntlResolved
