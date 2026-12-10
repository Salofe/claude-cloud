import indep
class S:
    def __init__(self,cfg):
        self.x=indep.Search(cfg.get('cap',2000),cfg.get('pvu',4)); self.sols=self.x.found; self.steps=0
    def tick(self,key,n=1): pass
    def lev(self,j,P,m,D,sv,a,ch):
        X=self.x; me=self
        orig=X.go
        X.limit=self.limit
        try: X.go(j,P,m,D,sv,None if a<0 else a,ch)
        finally: self.steps=X.n
        
