import JModelModuleObjectHeap
import JModelPipeline
import FlowModuleLiveFile
import Test262ModuleObject

/-!
The client with private names uses its own lexical extension. It
distinguishes private sigils and relational operators before feeding the
module body parser. A namespace self-edge names exactly the input file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleObjects
open Test262 Test262.ModuleObject
open Test262.ModuleLiveComposition (Created instantiate_iff)
open Flow (Runs System)
open Flow.Linear (machine)
open ModuleObjectHeap

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {f : Modules.File} {a : ModuleObject.Term} {name : String}

def privateLex (n : Nat) (text : String) : JsProof.Result Runtime.Tokens :=
  match ModuleDeferred.Lex.scan n true (bytes text) with
  | some ts => .ok ts
  | none => reject "module-private" "Unsupported private syntax or insufficient fuel"

theorem covered {line cs ts} (ok : ModuleDeferred.Lex.Scanned line cs ts) :
    ∃ n, ModuleDeferred.Lex.scan n line cs = some ts := by
  induction ok with
  | done => exact ⟨1,rfl⟩
  | next piece _ ih =>
    obtain ⟨n,rest⟩ := ih
    exact ⟨n+1,by simp only [ModuleDeferred.Lex.scan,piece,Option.bind_eq_bind,
      Option.bind_some,rest]; rfl⟩

theorem read_iff :
    (∃ n, Runs sys (decode (privateLex n) Read.body f.source) s a s) ↔ Read.Parsed f a := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨ts,lex,parsed,_⟩ := decode_iff.mp run
    unfold privateLex at lex
    cases h : ModuleDeferred.Lex.scan n true (bytes f.source) with
    | none => rw [h] at lex; cases lex
    | some tokens =>
      rw [h] at lex
      cases lex
      exact ⟨_,ModuleDeferred.Lex.scanned h,parsed⟩
  · rintro ⟨ts,scan,parsed⟩
    obtain ⟨n,lex⟩ := covered scan
    exact ⟨n,decode_iff.mpr ⟨ts,by rw [privateLex,lex],parsed,rfl⟩⟩

def SelfEdge (name : String) : Prop :=
  Modules.Links (Forward.db name) name .ready ∧
  (Forward.client name).locate (Forward.db name) "ns" = some ⟨name,"ns"⟩ ∧
  Created (Forward.db name) [] (Forward.graph name) (Forward.env name) ∧
  ModuleLive.get (Forward.env name) ⟨name,"ns"⟩ = some (.value (.space name)) ∧
  Runs machine (forward Forward.inert name [0,1]) Forward.handlers true Forward.handlers

theorem self_iff : SelfEdge name ↔ Forward.Verified name := by
  constructor
  · rintro ⟨link,locate,created,get,proxy⟩
    exact ⟨link,locate,instantiate_iff.mp created,get,forward_iff.mp proxy⟩
  · intro h
    exact ⟨h.graph,h.resolution,instantiate_iff.mpr h.initialized,h.target,forward_iff.mpr h.chain⟩

def Observation (name : String) : ModuleObject.Term → Prop
  | .prevent target => target = name ∧ SelfEdge name
  | .exported text =>
    (∀ call, Runs machine (publish call) DefaultClass.initial () DefaultClass.completed) ∧
    DefaultClass.completed.extra = some (.primitive (.text text)) ∧
    ∀ call, Objects.get call DefaultClass.completed 0 DefaultClass.field (.object 0) 1 =
      some (.normal (.primitive (.text text)),DefaultClass.completed)
  | .capture label n k =>
    Runs machine (nested label (.number (.ofNat n))) Capture.outer (.normal (.number (.ofNat k)))
      (Capture.inner (Capture.initialized label (.number (.ofNat n))))

theorem observed_iff : Observation name a ↔ Evaluates name a := by
  constructor
  · cases a with
    | prevent target => rintro ⟨rfl,h⟩; exact .prevent (self_iff.mp h)
    | exported text =>
      rintro ⟨run,assigned,field⟩
      exact .exported (fun c => published.mp (run c)) assigned (fun c => Objects.get_iff.mpr (field c))
    | capture => intro run; exact .capture (nested_iff.mp run)
  · intro h
    cases h with
    | prevent edge => exact ⟨rfl,self_iff.mpr edge⟩
    | exported run assigned field =>
      exact ⟨fun c => published.mpr (run c),assigned,fun c => Objects.get_iff.mp (field c)⟩
    | capture run => exact nested_iff.mpr run

def GraphObservation (sys : System W Q R) (s : W)
    (files : List Modules.File) : Prop :=
  ∃ f n, files = [f] ∧ ModuleSourceBinding.unique [f] = true ∧
      Flow.wp sys (decode (privateLex n) Read.body f.source)
        (fun a t => t = s ∧ Observation f.name a) s

theorem file (sys : System W Q R) (s : W) {files : List Modules.File} :
    ModuleObject.Pass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  constructor
  · intro p
    cases p with
    | parsed names src eval =>
      obtain ⟨n,run⟩ := (read_iff (sys := sys) (s := s)).mpr src
      exact ⟨_,n,rfl,names,_,s,run,rfl,observed_iff.mpr eval⟩
  · rintro ⟨f,n,rfl,names,a,t,run,rfl,ok⟩
    exact .parsed names (read_iff.mp ⟨n,run⟩) (observed_iff.mp ok)

end JsProof.JSCert.Registered.ModuleObjects
