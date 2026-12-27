from sweep import *
def two(a,h=.5):
 x=np.ascontiguousarray(a[S].assign(h=h).to_numpy(float))
 y=np.zeros((len(a),2))
 f=lib.two
 f.restype=None
 f(len(x),ct.c_void_p(x.ctypes.data),ct.c_void_p(y.ctypes.data))
 return pd.DataFrame(y,columns=['two','lambda'],index=a.index)
if __name__=='__main__':
 a=pd.read_csv('data/shapes.csv',float_precision='round_trip')
 x=two(a)
 assert (x.two>=a.step-1e-13).all()
 x.insert(0,'id',a.id)
 x.to_csv('data/two.csv',index=False)
 print('two readouts',len(a))
