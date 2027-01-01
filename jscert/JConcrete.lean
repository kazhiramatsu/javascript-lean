import JSyntaxOps
import JCatalog
import JFields
import JKernel
namespace JsProof.JSCert.Concrete
open Objects Values
set_option maxHeartbeats 5000000
def compute (cfg : Input) (k : String) (xs : List T) : Option T :=
  numeric k xs <|> descriptors k xs <|> heapOps k xs <|> refs k xs <|>
    control k xs <|> operators k xs <|> syntaxOps cfg k xs

def op (cfg : Input) (k : String) (xs : List T) : T := Id.run do
  if !xs.all T.ok then return .fault k
  let some (_,_,route) := catalog.find? (fun (name,n,_) => name == k && n == xs.length) | return .fault k
  match route with
  | "node" => return .node k xs
  | "pre" => return pre k
  | "text" =>
    let some (_,s) := literals.find? (·.1 == k) | return .fault k
    return text s
  | _ => return (compute cfg k xs).getD (.fault k)

def shape (t : T) : String :=
  match forms.find? (fun (k,n,_) => t.tag == k && t.args.length == n) with
  | some (_,_,s) => s
  | _ => ""

def sortOK (s : String) (x : T) : Bool := Id.run do
  if !x.ok then return false
  if s.startsWith "list " then return x.tag == "list"
  if s.startsWith "option " then return x == absent || (x.tag == "Some" && x.args.length == 1)
  if s.startsWith "specret " then return (x.tag == "specret_val" && x.args.length == 2) ||
    (x.tag == "specret_out" && x.args.length == 1)
  match s with
  | "int" | "env_loc" => return match x with
    | .z i => s == "int" || i ≥ 0
    | _ => false
  | "prop_name" | "class_name" | "string" => return x.ty == "string"
  | "bool" | "strictness_flag" | "provide_this_flag" => return x.ty == "bool"
  | "number" => return x.ty == "number"
  | "object_loc" => return x.ty == "object"
  | "prealloc" => return match x with
    | .val (.object i) => i < preNames.length
    | _ => false
  | "value" => return x.ty != ""
  | "prim" => return x.ty != "" && x.ty != "object"
  | "resvalue" => return x == emptyRV || x.ty != "" || x.tag == "ref"
  | "state" => return x.tag == "state" && x.args.length == 3 && (x.atN 0).tag == "list" &&
      (x.atN 1).tag == "list" && (match x.atN 2 with | .z i => decide (i > 0) | _ => false)
  | "object" => return x.tag == "object" && x.args.length == 3 && (match x.atN 0 with | .obj _ => true | _ => false)
  | "ref" | "res" => return x.tag == s && x.args.length == 3
  | "funcdecl" => return x.tag == "funcdecl_intro" && x.args.length == 3
  | "execution_ctx" => return x.tag == "ctx" && x.args.length == 4
  | "decl_env_record" | "lexical_env" | "label_set" | "propdefs" => return x.tag == "list"
  | "(string * option expr)" => return x.tag == "," && x.args.length == 2
  | "descriptor" => return match x with | .fields _ => true | _ => false
  | "attributes" | "attributes_data" | "attributes_accessor" | "full_descriptor" =>
    return match x with
    | .attr (.data ..) => s != "attributes_accessor"
    | .attr (.accessor ..) => s != "attributes_data"
    | _ => s == "full_descriptor" && x.tag == "full_descriptor_undef"
  | "(value -> ext_expr)" => return ["spec_to_boolean","spec_to_number","spec_to_object","spec_to_primitive_auto"].contains x.tag && x.args.isEmpty
  | "(value -> ext_spec)" => return ["spec_to_int32","spec_to_uint32"].contains x.tag && x.args.isEmpty
  | "(number -> number)" => return ["add_one","sub_one"].contains x.tag && x.args.isEmpty
  | "(number -> number -> number)" => return ("JsNumber.add" :: maths).contains x.tag && x.args.isEmpty
  | "(int -> int -> int)" => return (shifts ++ bitFns).contains x.tag && x.args.isEmpty
  | "Type" => return x.args.isEmpty && ["int","value","ref","attributes","descriptor","full_descriptor","string","list value","value * value"].contains x.tag
  | _ => return s != "" && (shape x == s || "ext_" ++ shape x == s)

def model (cfg : Input) : Model := ⟨T,fun s x => sortOK s x = true,op cfg,fun x => x = yes⟩

def allowed (cfg : Input) : Goal T → Bool
  | .javascript p o => p.ok && o.ok
  | .expr s c e o =>
    s.ok && c.ok && e.ok && o.ok &&
    (if e.tag == "spec_call_global_eval_1" && (e.atN 1).ty == "string" then
       (parseEntry cfg (e.atN 1) yes).isSome && (parseEntry cfg (e.atN 1) no).isSome
     else true)
  | .stat s c t o | .prog s c t o | .spec s c t o => s.ok && c.ok && t.ok && o.ok

inductive Checked (cfg : Input) : Goal T → Prop where
  | infer {g : Goal T} {xs : List (Goal T)} : allowed cfg g = true → Applies (model cfg) g xs →
      (∀ x ∈ xs, Checked cfg x) → Checked cfg g

theorem Checked.erase {cfg : Input} {g : Goal T} (d : Checked cfg g) : Derives (model cfg) g := by
  induction d with
  | infer _ r _ ih => exact .infer r ih
end JsProof.JSCert.Concrete
