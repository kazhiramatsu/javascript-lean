import Test262EnumerateTrapsClaims
import Test262Reflexivity

/-!
Synthetic Script regressions. Observe lookup order, receiver identity and the two installed helper environments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.EnumerateTraps.parse
#print axioms JsProof.Test262.EnumerateTraps.Program.run
#print axioms JsProof.Test262.EnumerateTraps.Program.check
#print axioms JsProof.Test262.EnumerateTraps.mode
#print axioms JsProof.Test262.EnumerateTraps.log_iff
#print axioms JsProof.Test262.EnumerateTraps.run_iff
#print axioms JsProof.Test262.EnumerateTraps.check_iff
#print axioms JsProof.Test262.EnumerateTraps.pass
#print axioms JsProof.Test262.EnumerateTraps.Pass.calls
#print axioms JsProof.Test262.EnumerateTraps.realm_installed
#print axioms JsProof.Test262.EnumerateTraps.Installed.recorded
#print axioms JsProof.Test262.EnumerateTraps.Installed.created
#print axioms JsProof.Test262.EnumerateTraps.Installed.guard
#print axioms JsProof.Test262.EnumerateTraps.Installed.absent
#print axioms JsProof.Test262.EnumerateTraps.Installed.present
#print axioms JsProof.Test262.EnumerateTraps.Installed.keys
#print axioms JsProof.Test262.EnumerateTraps.Installed.own
#print axioms JsProof.Test262.EnumerateTraps.Installed.read
#print axioms JsProof.Test262.EnumerateTraps.string_projection
#print axioms JsProof.Test262.EnumerateTraps.ordinary_names
#print axioms JsProof.Test262.EnumerateTraps.Installed.passive_keys
#print axioms JsProof.Test262.EnumerateTraps.Installed.passive_own
#print axioms JsProof.Test262.EnumerateTraps.Installed.active_keys
#print axioms JsProof.Test262.EnumerateTraps.Installed.active_own
#print axioms JsProof.Test262.EnumerateTraps.Installed.active_read

namespace Tests

def accepts (helper : Bool) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helper)

-- Both required variants succeed.
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = true := by kernel_rfl
example : accepts false "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {a:'a',b:2};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.values(p);\nassert.sameValue(s,\"@!.a+a.b+b\",s);" = true := by kernel_rfl
example : accepts false "var s = \"@\";\nvar data = {a:'a',b:2};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.values(p);\nassert.sameValue(s,\"@!.a+a.b+b\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {my:1,4:2,1:3};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.keys(p);\nassert.sameValue(s,\"@!.1.4.my\",s);" = true := by kernel_rfl
example : accepts false "var s = \"@\";\nvar data = {my:1,4:2,1:3};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.keys(p);\nassert.sameValue(s,\"@!.1.4.my\",s);" = false := by kernel_rfl
example : accepts false "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,y,r){x.push(y);}}))); assert.compareArray([\"ownKeys\",\"getOwnPropertyDescriptor\"],x);" = true := by kernel_rfl
example : accepts true "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,y,r){x.push(y);}}))); assert.compareArray([\"ownKeys\",\"getOwnPropertyDescriptor\"],x);" = false := by kernel_rfl

-- A mismatch prevents certification.
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z.a+z+a\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {x:3};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.keys(p);\nassert.sameValue(s,\"@!.x+x\",s);" = false := by kernel_rfl
example : accepts false "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,y,r){x.push(y);}}))); assert.compareArray([\"ownKeys\"],x);" = false := by kernel_rfl
example : accepts false "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,y,r){x.push(y);}}))); assert.compareArray([\"getOwnPropertyDescriptor\",\"ownKeys\"],x);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s + = \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts false "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,t,r){x.push(y);}}))); assert.compareArray([\"ownKeys\",\"getOwnPropertyDescriptor\"],x);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return\n a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a.z;\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar Proxy = {}; var data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(s,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,p);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return void 0;\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl
example : accepts false "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,y,r){x.push(y);return 4;}}))); assert.compareArray([\"ownKeys\",\"getOwnPropertyDescriptor\"],x);" = false := by kernel_rfl
example : accepts false "var x=[]; Object.keys(new Proxy([],new Proxy({},{get(t,y,r){x.push(y);}}))); assert.compareArray([\"ownKeys\",\"getOwnPropertyDescriptor\"],x); x.push(\"after\");" = false := by kernel_rfl
example : accepts true "var s = \"@\";\nvar data = {z:2,a:4};\nvar h = allowProxyTraps({\n  get: function(a,k,r) {\n    assert.sameValue(a,data); assert.sameValue(r,data);\n    s += \"+\" + k; return a[k];\n  },\n  getOwnPropertyDescriptor: function(b,m) {\n    assert.sameValue(b,data);\n    s += \".\" + m; return Object.getOwnPropertyDescriptor(b,m);\n  },\n  ownKeys: function(z) {\n    assert.sameValue(z,data);\n    s += \"!\"; return Object.getOwnPropertyNames(z);\n  }\n});\nvar c = allowProxyTraps({get:function(obj,name,unused) {\n  assert(name in obj, \"has \" + name); return obj[name];\n}});\nvar p = new Proxy(data,new Proxy(h,c));\nvar out = Object.entries(p);\nassert.sameValue(s,\"@!.z+z.a+a\",s);" = false := by kernel_rfl

end Tests
end JsProof.Test262.EnumerateTraps
