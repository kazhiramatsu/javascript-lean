import Test262ModuleCoordinationRead

/-!
Each imported name is a demand on the shared provider. Validate its
resolution in the complete, cyclic graph. The observer reads the same
deferred binding on each visit. Only the endpoint may publish a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleCoordination
open Modules (Item Request)
open ModuleSync (Phase Inputs)
open ModuleLive (Env UnitSource)
open Values (Datum)

def provide (name : String) : List Item :=
  [.declaration name .pure,.publish name name]

def provider := Modules.record
  (["done","resolveDone","rejectDone","first","resolveFirst","rejectFirst",
    "second","resolveSecond","rejectSecond","third","resolveThird","rejectThird"].flatMap provide)

def need (name : String) (keys : List String) : List Item :=
  keys.map fun k => .request {name} (.named k k)

def Root.record (e : Root) :=
  Modules.record (need e.shared ["done"] ++ [.request {name := e.start} .effect])

def Producer.record (a : Producer) :=
  Modules.record (need a.shared callers ++ [.request {name := a.observer} .effect] ++
    a.binding.toList.flatMap (fun b => provide b.key))

def delayed (owner name : String) : Item :=
  .request {name := owner, deferred := true} (.namespaceObject name)

def Watches.record (w : Watches) :=
  Modules.record (need w.shared w.imports ++ [delayed w.target w.localName])

def Bridge.record (d : Bridge) :=
  Modules.record (delayed d.target d.localName :: provide d.binding.key)

def Program.db (p : Program) : Modules.Table :=
  [(p.entry,.valid p.root.record),(p.shared,.valid provider),
    (p.start,.valid p.producer.record),(p.observer,.valid p.watches.record)] ++
    p.bridge.toList.map fun (name,d) => (name,.valid d.record)

def Program.graph (p : Program) : Bool :=
  p.root.shared == p.shared && p.producer.shared == p.shared && p.watches.shared == p.shared &&
  p.root.start == p.start && p.producer.observer == p.observer &&
  Modules.admissible p.root.record && Modules.admissible p.producer.record &&
  Modules.admissible p.watches.record &&
  match p.bridge,p.producer.binding with
  | none,some b => p.watches.target == p.start && b.key == p.watches.key
  | some (name,d),none => Modules.admissible d.record &&
      p.watches.target == name && d.target == p.start && d.binding.key == p.watches.key
  | _,_ => false

def Program.atPhase (p : Program) (phase : Phase) : Inputs :=
  ⟨p.db,fun name =>
    if name = p.start then phase
    else if name = p.shared then .evaluated true
    else if name = p.observer then match phase with
      | .evaluating => .evaluating
      | .asynchronous => .evaluated false
      | _ => .evaluated true
    else if name = p.entry then phase
    else .linked false⟩

def Program.probes (p : Program) : Observations :=
  ⟨p.watches.initial,p.watches.suspended,p.watches.completed,p.root.assertions.expected⟩

def Program.provided (p : Program) : Option Binding :=
  match p.bridge with
  | none => p.producer.binding
  | some (_,d) => some d.binding

-- A direct read sees a cached evaluation. An intermediate module only
-- initializes its mutable binding on the first successful access.
def Program.unitSource (p : Program) (b : Binding) : UnitSource :=
  ⟨p.watches.target,[.declaration b.key (.lexical false (.literal b.value)),.publish b.key b.key]⟩

def Program.linked (p : Program) (b : Binding) : ModuleDeferred.Linked Env where
  names := [b.key]
  body s :=
    match ModuleLive.run p.db s [p.unitSource b] with
    | some t => (.ok (),t)
    | none => (.error .reference,s)
  binding s k :=
    match ModuleLive.readExport p.db s p.watches.target k with
    | some (.value v) => .ok v
    | some (.raised e) => .error e
    | none => .error .reference

def Program.before (p : Program) (b : Binding) (s : Env) :
    Option (ModuleDeferred.Cell Env) := do
  if p.bridge.isSome then return ⟨s,none⟩
  return ⟨← ModuleLive.run p.db s [p.unitSource b],some (.ok ())⟩

def result (p : Program) : Option Datum := do
  let b ← p.provided
  let s ← ModuleLive.instantiate p.db [p.unitSource b]
  let c ← p.before b s
  let f := ModuleDeferred.get (p.linked b) (.name p.watches.key)
  let (.ok (.scalar v),⟨_,some (.ok ())⟩) ←
    ModuleSync.demand (p.atPhase (.evaluated true)) p.watches.target f c | none
  return v

end JsProof.Test262.ModuleCoordination
