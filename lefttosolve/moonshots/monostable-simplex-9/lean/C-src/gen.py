import json,sys
S='/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/mono/C/'
CH=int(sys.argv[1]); NCH=int(sys.argv[2]) if sys.argv[2] else None
W=json.load(open(S+'W.json'))
P=[sum(v*128**i for i,v in enumerate(y)) for y in W]
assert all(len(y)==9 and max(y)<128 for y in W)
chunks=[P[i:i+CH] for i in range(0,len(P),CH)]
K=len(chunks)
base=open(S+'base.lean').read()
base=base.replace('(ms9C_G k).drop 500','(ms9C_G k).drop %d'%CH).replace('first `500 k` patterns','first `%d k` patterns'%CH)
assert '.drop %d'%CH in base
out=[base]
for k,c in enumerate(chunks):
    out.append('/-- Packed weights, chunk %d. -/\ndef ms9C_W%d : List ℕ := [%s]\n'%(k,k,', '.join(map(str,c))))
use=range(K) if NCH is None else range(NCH)
for k in use:
    out.append('theorem ms9C_chunk%d : ms9C_allOK ((ms9C_G %d).take %d) ms9C_W%d = true := by decide +kernel\n'%(k,k,CH,k))
if NCH is None:
    out.append('''theorem ms9C_G_end : ms9C_G %d = [] := by decide +kernel

theorem ms9C_step (k : ℕ) (W : List ℕ) (h1 : ms9C_allOK ((ms9C_G k).take %d) W = true)
    (h2 : ∀ p ∈ ms9C_G (k + 1), ∃ y, ms9C_check p y = true) :
    ∀ p ∈ ms9C_G k, ∃ y, ms9C_check p y = true := by
  intro p hp
  rw [← List.take_append_drop %d (ms9C_G k), List.mem_append] at hp
  rcases hp with hp | hp
  · exact ms9C_allOK_mem _ _ h1 p hp
  · exact h2 p hp

theorem ms9C_gen_ok : ∀ p ∈ gen 9, ∃ y, ms9C_check p y = true := by
  have h%d : ∀ p ∈ ms9C_G %d, ∃ y, ms9C_check p y = true := by
    rw [ms9C_G_end]
    intro p hp
    simp at hp
'''%(K,CH,CH,K,K))
    out[-1]=out[-1]+''.join('  have h%d := ms9C_step %d ms9C_W%d ms9C_chunk%d h%d\n'%(k,k,k,k,k+1) for k in reversed(range(K)))+'  exact h0\n'
    out.append(open(S+'final.lean').read().split('theorem ms9C_gen_ok : ∀ p ∈ gen 9, ∃ y, ms9C_check p y = true := sorry')[0].replace('/-! ### From','/-! ### From') )
    fin=open(S+'final.lean').read().split('theorem ms9C_gen_ok : ∀ p ∈ gen 9, ∃ y, ms9C_check p y = true := sorry')[1]
    out.append(fin)
else:
    out.append('\nend OMA.Physics.MonostableSimplexNine\n')
open(sys.argv[3],'w').write('\n'.join(out))
