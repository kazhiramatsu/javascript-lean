import Test262ClassStampSyntax

/-!
ECMA-262 (2025) 7.3.27–33. Private installation checks the slot on
the actual receiver. Reinstalling a field, method, or accessor with the
same private name fails without changing the previous element. Private
methods precede the source-ordered fields. A throwing initializer stops
the traversal.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

def fieldValue (receiver owner : ObjectId) (h : Store) (field : Field) : Option Computed := do
  let result ← perform (applyCode 2) h ⟨owner,receiver,.undef⟩ field.init
  -- The accepted writing helper performs its assignment and falls through.
  match field.init with
  | .capture _ => return result.map (fun _ => .undef)
  | _ => return result

def fields (receiver owner : ObjectId) (h : Store) : List Field → Option Initialized
  | [] => some (.normal (),h)
  | f :: rest => do
    let out ← fieldValue receiver owner h f
    out.bind fun value next => do
      let installed ← defineField receiver owner f value next
      installed.bind fun _ final => fields receiver owner final rest

def installLayer (receiver : ObjectId) (h : Store) (layer : Layer) : Option Initialized :=
  (addMethods receiver layer.owner h layer.methods).bind fun _ next =>
    fields receiver layer.owner next layer.fields

def introduce (h : Store) (cls : ClassDecl) : Option Initialized := do
  let parent ← match cls.parent with
    | none => some none
    | some p => (lookup p h.extra.classes).map some
  let (layout,next) ← links h parent
  let (layout,next) ← layout.build next cls.members
  let clsInfo : Installed :=
    ⟨layout.ctor,layout.proto,inherited parent ++ [layout.perInstance]⟩
  let ready := {next with extra := {next.extra with classes := (cls.name,clsInfo)::next.extra.classes}}
  installLayer layout.ctor ready layout.perClass

def introduceAll (h : Store) : List Decl → Option Store
  | [] => some h
  | decl :: rest => do
    let (.normal (),next) ← introduce h decl.spec | none
    introduceAll next rest

inductive Declared : Store → List Decl → Store → Prop where
  | done : Declared h [] h
  | next : introduce h d.spec = some (.normal (),after) → Declared after rest final →
      Declared h (d :: rest) final

theorem declared {h decls final} (ok : introduceAll h decls = some final) :
    Declared h decls final := by
  induction decls generalizing h with
  | nil => cases ok; exact .done
  | cons d rest ih =>
    rw [introduceAll] at ok
    obtain ⟨⟨out,next⟩,ran,ok⟩ := splitBind ok
    cases out with
    | normal u => cases u; exact .next ran (ih ok)
    | _ => cases ok

theorem repeated (h : Store) (a : Address) (first second : Slot)
    (free : findSlot h a = none) :
    install h a first = (.normal (),putSlot h a first) ∧
    install (putSlot h a first) a second = (.typeError,putSlot h a first) := by
  constructor
  · rw [install,free]
  · rw [install,find_put]

theorem methods_first {receiver h next} {layer : Layer}
    (ok : addMethods receiver layer.owner h layer.methods = (.normal (),next)) :
    installLayer receiver h layer = fields receiver layer.owner next layer.fields := by
  rw [installLayer,ok]
  rfl

theorem duplicate_method {receiver h} {layer : Layer} {name slot old rest}
    (first : layer.methods = (name,slot) :: rest)
    (present : findSlot h ⟨receiver,layer.owner,name⟩ = some old) :
    installLayer receiver h layer = some (.typeError,h) := by
  rw [installLayer,first,addMethods,install,present]
  rfl

theorem field_reinstall {receiver owner h key v old rest}
    (present : findSlot h ⟨receiver,owner,key⟩ = some old) :
    fields receiver owner h (⟨key,true,.value (.literal v)⟩ :: rest) = some (.typeError,h) := by
  have fail : defineField receiver owner ⟨key,true,.value (.literal v)⟩ v h =
      some (.typeError,h) := by
    change some (install h ⟨receiver,owner,key⟩ (.field v)) = _
    rw [install,present]
  change (defineField receiver owner ⟨key,true,.value (.literal v)⟩ v h >>= fun installed =>
    installed.bind (fun _ final => fields receiver owner final rest)) = _
  rw [fail]
  rfl

theorem before_later_field {receiver owner h key name rest}
    (missing : findSlot h ⟨receiver,owner,key⟩ = none) :
    fields receiver owner h (⟨name,false,.read .self key⟩ :: rest) = some (.typeError,h) := by
  have fail : fieldValue receiver owner h ⟨name,false,.read .self key⟩ =
      some (.typeError,h) := by
    change (privateRead (applyCode 2) h ⟨receiver,owner,key⟩ >>= fun result => some result) = _
    rw [(wrong_brand _ _ _ .undef missing).1]
    rfl
  rw [fields,fail]
  rfl

theorem abrupt_initializer {receiver owner h field after value}
    (raised : fieldValue receiver owner h field = some (.throwValue value,after))
    (later : List Field) :
    fields receiver owner h (field :: later) = some (.throwValue value,after) := by
  rw [fields,raised]
  rfl

theorem helper_falls_through (receiver owner : ObjectId) (h : Store) (name : String) :
    fieldValue receiver owner h ⟨name,false,.capture (.literal (.flag true))⟩ =
      some (.normal .undef,{h with extra := {h.extra with cell := .flag true}}) := rfl
end JsProof.Test262.Classes.Stamp
