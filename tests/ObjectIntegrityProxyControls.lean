import ObjectIntegrityProxy
import Test262Reflexivity

/-! The Node controls independently operate on native proxies. Compare the
order of method lookups and calls, the result, and the target after both
normal and abrupt completions. A throwing accessor must never be called. -/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Integrity.Proxy.Controls

private inductive Shape where
  | openData | closedData | fixedData | frozenData | getter | empty
  deriving DecidableEq

private inductive Behavior where
  | delegate | absent | revoked | revokeLookup | refuse | refuseClosed | lie | throwFirst
  | lostKey | extraKey | duplicate | throwKeys | hide | vanished | throwOwn
  | unchanged | dropWrite | failedSecond | throwSecond | throwAfterWrite
  | lieExtensible | closeOnCheck | throwCheck
  deriving DecidableEq

private structure History where
  log : List String := []
  revoked : Bool := false

private abbrev H := Heap History
private def mark (h : H) (s : String) : H :=
  { h with extra := { h.extra with log := h.extra.log ++ [s] } }

private def x : Key := .string [120]
private def y : Key := .string [121]
private def z : Key := .string [122]
private def one := Value.primitive (.number (Values.Number.ofNat 1))
private def key (k : Key) := if k = x then "x" else if k = y then "y" else "z"

private def start : Shape → Object
  | .empty => {}
  | .getter => ({} : Object).put x (.accessor (some 4) none true true)
  | .fixedData => ({} : Object).put x (.data one true true false)
  | .frozenData => close (({} : Object).put x (.data one false true false))
  | shape =>
    let o := (({} : Object).put x (.fresh one)).put y (.fresh one)
    if shape = .closedData then close o else o

private def desc : Option Descriptor → String
  | none => "-"
  | some (.data _ true _ true) => "w+"
  | some (.data _ true _ false) => "w-"
  | some (.data _ false _ true) => "r+"
  | some (.data _ false _ false) => "r-"
  | some (.accessor _ _ _ c) => if c then "a+" else "a-"

private def state (h : H) : List String :=
  let o := (h.node 0).getD {}
  [if o.extensible then "open" else "closed",desc (o.own x),desc (o.own y)]

private def name : Proxies.Method → String
  | .preventExtensions => "prevent"
  | .isExtensible => "extensible"
  | .keys => "keys"
  | .own => "own"
  | .define => "define"
  | _ => "unexpected"

private def lookup (b : Behavior) (h : H) (_ : ObjectId) (m : Proxies.Method) :
    Outcome History (Option ObjectId) :=
  let t := mark h ("?" ++ name m)
  if b = .absent then (.normal none,t)
  else if b = .revokeLookup then (.normal (some 3),{ t with extra := { t.extra with revoked := true } })
  else (.normal (some 3),t)

private def traps (b : Behavior) : Proxies.Hooks History := {Proxies.inert with
  link := fun h i =>
    if i = 1 then (if h.extra.revoked then .revoked else .live 0 2) else .ordinary
  lookup := lookup b
  keys := fun h _ _ i =>
    let t := mark h "keys"
    let keys := ((t.node i).getD {}).ownKeys
    match b with
    | .throwKeys => (.throwValue one,t)
    | .lostKey => (.normal [x],t)
    | .extraKey => (.normal (keys ++ [z]),t)
    | .duplicate => (.normal [x,x],t)
    | _ => (.normal keys,t)
  own := fun h _ _ i k =>
    let t := mark h ("own:" ++ key k)
    let o := (t.node i).getD {}
    if b = .throwOwn then (.throwValue one,t)
    else if b = .hide then (.normal .missing,t)
    else
      let u := if b = .vanished then t.setNode i (o.erase y) else t
      let hit := ((u.node i).getD {}).own k
      (.normal ((hit.map Proxies.Report.full).getD .missing),u) }

private def hooks (b : Behavior) : Hooks History where
  base := traps b
  prevent h _ _ i :=
    let t := mark h "prevent"
    let o := (t.node i).getD {}
    match b with
    | .lie => (.normal true,t)
    | .refuse => (.normal false,t)
    | .refuseClosed => (.normal false,t.setNode i (close o))
    | .throwFirst => (.throwValue one,t)
    | _ => (.normal true,t.setNode i (close o))
  extensible h _ _ i :=
    let t := mark h "extensible"
    let o := (t.node i).getD {}
    match b with
    | .lieExtensible => (.normal (!o.extensible),t)
    | .closeOnCheck => (.normal false,t.setNode i (close o))
    | .throwCheck => (.throwValue one,t)
    | _ => (.normal o.extensible,t)
  define h _ _ i k fields :=
    let suffix := if fields.writable = some false then ":freeze" else ":seal"
    let t := mark h ("define:" ++ key k ++ suffix)
    if b = .unchanged then (.normal true,t)
    else if b = .failedSecond ∧ k = y then (.normal false,t)
    else if b = .throwSecond ∧ k = y then (.throwValue one,t)
    else
      let requested := if b = .dropWrite then fixed else fields
      match ordinary.define t i k requested with
      | none => (.typeError,t)
      | some out => if b = .throwAfterWrite then (.throwValue one,out.2) else out

private def finish : Objects.Completion Value → String
  | .typeError => "TypeError"
  | .throwValue _ => "thrown"
  | .normal (.object 1) => "self"
  | .normal (.primitive (.flag true)) => "true"
  | .normal (.primitive (.flag false)) => "false"
  | _ => "unexpected"

private def probe (shape : Shape) (task : Task) (b : Behavior) : List String :=
  let initial : H := ⟨[start shape,{},{},{},{}],{ revoked := decide (b = .revoked) }⟩
  match Integrity.apply (ops (hooks b)) initial (.object 1) task with
  | none => ["unsupported"]
  | some (tag,t) => t.extra.log ++ [finish tag] ++ state t

theorem openData_set_frozen_delegate : probe .openData (.set .frozen) .delegate =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","?own","own:y","?define","define:y:freeze","self","closed","r-","r-"] := by kernel_rfl

theorem openData_set_frozen_absent : probe .openData (.set .frozen) .absent =
    ["?prevent","?keys","?own","?define","?own","?define","self","closed","r-","r-"] := by kernel_rfl

theorem openData_set_frozen_revoked : probe .openData (.set .frozen) .revoked =
    ["TypeError","open","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_revokeLookup : probe .openData (.set .frozen) .revokeLookup =
    ["?prevent","prevent","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_refuse : probe .openData (.set .frozen) .refuse =
    ["?prevent","prevent","TypeError","open","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_refuseClosed : probe .openData (.set .frozen) .refuseClosed =
    ["?prevent","prevent","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_lie : probe .openData (.set .frozen) .lie =
    ["?prevent","prevent","TypeError","open","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_throwFirst : probe .openData (.set .frozen) .throwFirst =
    ["?prevent","prevent","thrown","open","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_lostKey : probe .openData (.set .frozen) .lostKey =
    ["?prevent","prevent","?keys","keys","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_extraKey : probe .openData (.set .frozen) .extraKey =
    ["?prevent","prevent","?keys","keys","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_duplicate : probe .openData (.set .frozen) .duplicate =
    ["?prevent","prevent","?keys","keys","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_throwKeys : probe .openData (.set .frozen) .throwKeys =
    ["?prevent","prevent","?keys","keys","thrown","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_hide : probe .openData (.set .frozen) .hide =
    ["?prevent","prevent","?keys","keys","?own","own:x","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_vanished : probe .openData (.set .frozen) .vanished =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","?own","own:y","self","closed","r-","-"] := by kernel_rfl

theorem openData_set_frozen_throwOwn : probe .openData (.set .frozen) .throwOwn =
    ["?prevent","prevent","?keys","keys","?own","own:x","thrown","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_unchanged : probe .openData (.set .frozen) .unchanged =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_frozen_dropWrite : probe .openData (.set .frozen) .dropWrite =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","TypeError","closed","w-","w+"] := by kernel_rfl

theorem openData_set_frozen_failedSecond : probe .openData (.set .frozen) .failedSecond =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","?own","own:y","?define","define:y:freeze","TypeError","closed","r-","w+"] := by kernel_rfl

theorem openData_set_frozen_throwSecond : probe .openData (.set .frozen) .throwSecond =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","?own","own:y","?define","define:y:freeze","thrown","closed","r-","w+"] := by kernel_rfl

theorem openData_set_frozen_throwAfterWrite : probe .openData (.set .frozen) .throwAfterWrite =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","thrown","closed","r-","w+"] := by kernel_rfl

theorem openData_set_sealed_delegate : probe .openData (.set .sealed) .delegate =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","?define","define:y:seal","self","closed","w-","w-"] := by kernel_rfl

theorem openData_set_sealed_absent : probe .openData (.set .sealed) .absent =
    ["?prevent","?keys","?define","?define","self","closed","w-","w-"] := by kernel_rfl

theorem openData_set_sealed_hide : probe .openData (.set .sealed) .hide =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","?define","define:y:seal","self","closed","w-","w-"] := by kernel_rfl

theorem openData_set_sealed_throwOwn : probe .openData (.set .sealed) .throwOwn =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","?define","define:y:seal","self","closed","w-","w-"] := by kernel_rfl

theorem openData_set_sealed_unchanged : probe .openData (.set .sealed) .unchanged =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","TypeError","closed","w+","w+"] := by kernel_rfl

theorem openData_set_sealed_failedSecond : probe .openData (.set .sealed) .failedSecond =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","?define","define:y:seal","TypeError","closed","w-","w+"] := by kernel_rfl

theorem openData_set_sealed_throwSecond : probe .openData (.set .sealed) .throwSecond =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","?define","define:y:seal","thrown","closed","w-","w+"] := by kernel_rfl

theorem fixedData_set_sealed_delegate : probe .fixedData (.set .sealed) .delegate =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","self","closed","w-","-"] := by kernel_rfl

theorem fixedData_set_frozen_delegate : probe .fixedData (.set .frozen) .delegate =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","self","closed","r-","-"] := by kernel_rfl

theorem getter_set_sealed_delegate : probe .getter (.set .sealed) .delegate =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","self","closed","a-","-"] := by kernel_rfl

theorem getter_set_frozen_delegate : probe .getter (.set .frozen) .delegate =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:seal","self","closed","a-","-"] := by kernel_rfl

theorem empty_set_sealed_delegate : probe .empty (.set .sealed) .delegate =
    ["?prevent","prevent","?keys","keys","self","closed","-","-"] := by kernel_rfl

theorem empty_set_frozen_delegate : probe .empty (.set .frozen) .delegate =
    ["?prevent","prevent","?keys","keys","self","closed","-","-"] := by kernel_rfl

theorem fixedData_set_frozen_unchanged : probe .fixedData (.set .frozen) .unchanged =
    ["?prevent","prevent","?keys","keys","?own","own:x","?define","define:x:freeze","TypeError","closed","w-","-"] := by kernel_rfl

theorem fixedData_set_sealed_unchanged : probe .fixedData (.set .sealed) .unchanged =
    ["?prevent","prevent","?keys","keys","?define","define:x:seal","self","closed","w-","-"] := by kernel_rfl

theorem openData_check_frozen_delegate : probe .openData (.check .frozen) .delegate =
    ["?extensible","extensible","false","open","w+","w+"] := by kernel_rfl

theorem openData_check_frozen_lieExtensible : probe .openData (.check .frozen) .lieExtensible =
    ["?extensible","extensible","TypeError","open","w+","w+"] := by kernel_rfl

theorem openData_check_frozen_closeOnCheck : probe .openData (.check .frozen) .closeOnCheck =
    ["?extensible","extensible","?keys","keys","?own","own:x","false","closed","w+","w+"] := by kernel_rfl

theorem openData_check_frozen_throwCheck : probe .openData (.check .frozen) .throwCheck =
    ["?extensible","extensible","thrown","open","w+","w+"] := by kernel_rfl

theorem openData_check_frozen_revoked : probe .openData (.check .frozen) .revoked =
    ["TypeError","open","w+","w+"] := by kernel_rfl

theorem openData_check_frozen_absent : probe .openData (.check .frozen) .absent =
    ["?extensible","false","open","w+","w+"] := by kernel_rfl

theorem closedData_check_sealed_delegate : probe .closedData (.check .sealed) .delegate =
    ["?extensible","extensible","?keys","keys","?own","own:x","false","closed","w+","w+"] := by kernel_rfl

theorem closedData_check_frozen_delegate : probe .closedData (.check .frozen) .delegate =
    ["?extensible","extensible","?keys","keys","?own","own:x","false","closed","w+","w+"] := by kernel_rfl

theorem frozenData_check_sealed_delegate : probe .frozenData (.check .sealed) .delegate =
    ["?extensible","extensible","?keys","keys","?own","own:x","true","closed","r-","-"] := by kernel_rfl

theorem frozenData_check_frozen_delegate : probe .frozenData (.check .frozen) .delegate =
    ["?extensible","extensible","?keys","keys","?own","own:x","true","closed","r-","-"] := by kernel_rfl

theorem empty_check_sealed_closeOnCheck : probe .empty (.check .sealed) .closeOnCheck =
    ["?extensible","extensible","?keys","keys","true","closed","-","-"] := by kernel_rfl

theorem frozenData_check_sealed_hide : probe .frozenData (.check .sealed) .hide =
    ["?extensible","extensible","?keys","keys","?own","own:x","TypeError","closed","r-","-"] := by kernel_rfl

theorem closedData_check_sealed_lieExtensible : probe .closedData (.check .sealed) .lieExtensible =
    ["?extensible","extensible","TypeError","closed","w+","w+"] := by kernel_rfl

end JsProof.Objects.Integrity.Proxy.Controls

#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_absent
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_revoked
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_revokeLookup
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_refuse
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_refuseClosed
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_lie
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_throwFirst
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_lostKey
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_extraKey
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_duplicate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_throwKeys
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_hide
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_vanished
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_throwOwn
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_unchanged
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_dropWrite
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_failedSecond
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_throwSecond
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_frozen_throwAfterWrite
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_absent
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_hide
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_throwOwn
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_unchanged
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_failedSecond
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_set_sealed_throwSecond
#print axioms JsProof.Objects.Integrity.Proxy.Controls.fixedData_set_sealed_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.fixedData_set_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.getter_set_sealed_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.getter_set_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.empty_set_sealed_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.empty_set_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.fixedData_set_frozen_unchanged
#print axioms JsProof.Objects.Integrity.Proxy.Controls.fixedData_set_sealed_unchanged
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_check_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_check_frozen_lieExtensible
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_check_frozen_closeOnCheck
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_check_frozen_throwCheck
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_check_frozen_revoked
#print axioms JsProof.Objects.Integrity.Proxy.Controls.openData_check_frozen_absent
#print axioms JsProof.Objects.Integrity.Proxy.Controls.closedData_check_sealed_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.closedData_check_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.frozenData_check_sealed_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.frozenData_check_frozen_delegate
#print axioms JsProof.Objects.Integrity.Proxy.Controls.empty_check_sealed_closeOnCheck
#print axioms JsProof.Objects.Integrity.Proxy.Controls.frozenData_check_sealed_hide
#print axioms JsProof.Objects.Integrity.Proxy.Controls.closedData_check_sealed_lieExtensible
