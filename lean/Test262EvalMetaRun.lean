import Test262EvalMetaContext

/-!
Once the entire payload has been checked, only supported operations execute. SuperProperty consults the live prototype of the home object and preserves the original receiver. A blocked expression leaves the entire heap untouched before exception allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalMeta
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

structure Memory where
  assigned : V := .primitive .null
  marker : Bool := false
  called : Bool := false

abbrev Heap := Objects.Heap Memory

def syntaxCtor := 2
def syntaxProto := 3
def targetId := 4
def homeId := 6
def methodId := 7
def home : Object := {prototype := some 0,properties :=
  [(key "test262",.fresh (.primitive .null)),(key "method",.fresh (.object methodId))]}

def initial : Heap := {
  extra := {}
  nodes := [{},{prototype := some 0},fn 1 "SyntaxError" 1 [link syntaxProto false],
    {prototype := some 0,properties := [hidden "constructor" (.object syntaxCtor) true]},
    fn 1 "getNewTarget" 0 [link 5 true],
    {prototype := some 0,properties := [hidden "constructor" (.object targetId) true]},
    home,fn 1 "method" 0] }

/-- The admitted objects contain data properties only. Any invocation of the
hook marks an unsupported path. Success requires an ordinary normal read. -/
def unexpected : Objects.Calls Memory := fun _ _ _ h =>
  (.typeError,{h with extra := {h.extra with called := true}})

def mark (h : Heap) : Heap := {h with extra := {h.extra with marker := true}}
def save (h : Heap) (v : V) : Heap := {h with extra := {h.extra with assigned := v}}

def property (frame : Frame) (name : Text) (h : Heap) :
    Option (EvalResult.Completion × Heap) := do
  let .method id receiver := frame | none
  let obj ← h.node id
  let some base := obj.prototype | none
  let (.normal v,t) ← Objects.get unexpected h base (.string name) receiver h.nodes.length | none
  pure (.normal v,t)

def PropertyRead (frame : Frame) (name : Text) (h : Heap)
    (c : EvalResult.Completion) (t : Heap) :=
  ∃ id receiver obj base v, frame = .method id receiver ∧ h.node id = some obj ∧
    obj.prototype = some base ∧ c = .normal v ∧
    Objects.Get unexpected h base (.string name) receiver h.nodes.length (.normal v,t)

theorem property_iff {frame name h c t} :
    property frame name h = some (c,t) ↔ PropertyRead frame name h c t := by
  constructor
  · intro ok
    cases frame with
    | method id receiver =>
      obtain ⟨o,node,ok⟩ := unpack ok
      cases parent : o.prototype with
      | none => rw [parent] at ok; cases ok
      | some base =>
        rw [parent] at ok
        obtain ⟨⟨found,z⟩,read,ok⟩ := unpack ok
        cases found with
        | normal v =>
          cases ok
          exact ⟨id,receiver,o,base,v,rfl,node,parent,rfl,Objects.get_iff.mpr read⟩
        | _ => cases ok
    | _ => cases ok
  · rintro ⟨id,receiver,obj,base,v,rfl,node,parent,rfl,got⟩
    refine repack node ?_
    rw [parent]
    exact repack (Objects.get_iff.mp got) rfl

def evaluate (site : SiteInfo) (direct _strict : Bool) (b : Body) (h : Heap) :
    Option (EvalResult.Completion × Heap) := do
  guard direct
  match b with
  | .target => pure (.normal (← site.frame.newTarget),h)
  | .property x => property site.frame x h
  | .computed => property site.frame (ascii "true") (mark h)
  | .superCall _ => none

def decode (site : SiteInfo) (direct : Bool) (text : Text) : Option (EvalResult.Decoded Body) := do
  let b ← inner text
  match violation site direct b with
  | some _ => pure .syntaxError
  | none => pure (.body false b)

def engine (site : SiteInfo) (direct : Bool) : Engine Body Heap :=
  ⟨decode site direct,evaluate site⟩

def run (site : SiteInfo) (caller : Bool) (c : Call) :=
  EvalResult.perform (engine site c.direct) true ⟨caller,c.direct⟩ (.primitive (.text c.text))

def Runs (site : SiteInfo) (caller : Bool) (c : Call) (h : Heap) (out : EvalResult.Completion)
    (t : Heap) :=
  EvalResult.Performs (engine site c.direct) true ⟨caller,c.direct⟩
    (.primitive (.text c.text)) h out t

theorem run_iff {site caller c h out t} :
    run site caller c h = some (out,t) ↔ Runs site caller c h out t :=
  EvalResult.perform_iff

theorem syntax_first {site caller} {c : Call} {h b r} (parsed : inner c.text = some b)
    (bad : violation site c.direct b = some r) :
    Runs site caller c h .syntaxError h := by
  refine .invalid rfl rfl (repack parsed ?_)
  rw [bad]
  rfl

theorem clean {site caller} {c : Call} {h b out t} (parsed : inner c.text = some b)
    (ok : violation site c.direct b = none)
    (ran : evaluate site c.direct (c.direct && caller || false) b h = some (out,t)) :
    Runs site caller c h (EvalResult.transfer out) t := by
  refine .complete (directive := false) (body := b) rfl rfl (repack parsed ?_) ran
  rw [ok]
  rfl

theorem arrow_target {text} (parsed : inner text = some .target)
    (caller n v h) :
    Runs ⟨.ordinary v,n⟩ caller ⟨true,text⟩ h (.normal v) h :=
  clean (out := .normal v) parsed (ordinary v n [] .plain).1 rfl

theorem indirect_rejected {text b} (parsed : inner text = some b)
    (site caller h) : Runs site caller ⟨false,text⟩ h .syntaxError h :=
  syntax_first parsed (indirect site b)

theorem computed_skip {text} (parsed : inner text = some .computed) (caller h v n) :
    Runs ⟨.ordinary v,n⟩ caller ⟨true,text⟩ h .syntaxError h :=
  syntax_first parsed (show violation ⟨.ordinary v,n⟩ true .computed = some .superProperty
    by rw [arrow]; rfl)

theorem arguments_skip {text} (parsed : inner text = some (.superCall .argument))
    (caller h home receiver n) :
    Runs ⟨.method home receiver,n⟩ caller ⟨true,text⟩ h .syntaxError h :=
  syntax_first parsed (method home receiver n [] .argument).2

end JsProof.Test262.EvalMeta
